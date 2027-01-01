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
/-- The canonical keys on 7 active vertices and adjacency mask 61117. -/
noncomputable def group7Mask61117 : List PatternKey := [⟨7, 61117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61117, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61117, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117,
    0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 0, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 2, 2, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61117, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 61117, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 61117, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61117, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117,
    3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 3, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 3, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61117, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 61117, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 4, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 61117, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61117, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117,
    4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 7, 7,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 7, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61117, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 7, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 61117, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 9, 10, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 61117, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61117, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61117, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61117, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61117, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_61117_valid : ∀ k ∈ group7Mask61117, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (61117 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 35774. -/
noncomputable def v35774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 0 ⟨7, 61117, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35775. -/
noncomputable def v35775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 1 ⟨7, 61117, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35776. -/
noncomputable def v35776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 2 ⟨7, 61117, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35777. -/
noncomputable def v35777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 3 ⟨7, 61117, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35778. -/
noncomputable def v35778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 4 ⟨7, 61117, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35779. -/
noncomputable def v35779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 5 ⟨7, 61117, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35780. -/
noncomputable def v35780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 6 ⟨7, 61117, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35781. -/
noncomputable def v35781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 7 ⟨7, 61117, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35782. -/
noncomputable def v35782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 8 ⟨7, 61117, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35783. -/
noncomputable def v35783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 9 ⟨7, 61117, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35784. -/
noncomputable def v35784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 10 ⟨7, 61117, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35785. -/
noncomputable def v35785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 11 ⟨7, 61117, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35786. -/
noncomputable def v35786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 12 ⟨7, 61117, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35787. -/
noncomputable def v35787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 13 ⟨7, 61117, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35788. -/
noncomputable def v35788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 14 ⟨7, 61117, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35789. -/
noncomputable def v35789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 15 ⟨7, 61117, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35790. -/
noncomputable def v35790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 16 ⟨7, 61117, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35791. -/
noncomputable def v35791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 17 ⟨7, 61117, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35792. -/
noncomputable def v35792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 18 ⟨7, 61117, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35793. -/
noncomputable def v35793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 19 ⟨7, 61117, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35794. -/
noncomputable def v35794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 20 ⟨7, 61117, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35795. -/
noncomputable def v35795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 21 ⟨7, 61117, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35796. -/
noncomputable def v35796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 22 ⟨7, 61117, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35797. -/
noncomputable def v35797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 23 ⟨7, 61117, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35798. -/
noncomputable def v35798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 24 ⟨7, 61117, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35799. -/
noncomputable def v35799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 25 ⟨7, 61117, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35800. -/
noncomputable def v35800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 26 ⟨7, 61117, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35801. -/
noncomputable def v35801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 27 ⟨7, 61117, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35802. -/
noncomputable def v35802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 28 ⟨7, 61117, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35803. -/
noncomputable def v35803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 29 ⟨7, 61117, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35804. -/
noncomputable def v35804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 30 ⟨7, 61117, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35805. -/
noncomputable def v35805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 31 ⟨7, 61117, 4, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35806. -/
noncomputable def v35806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 32 ⟨7, 61117, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35807. -/
noncomputable def v35807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 33 ⟨7, 61117, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35808. -/
noncomputable def v35808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 34 ⟨7, 61117, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35809. -/
noncomputable def v35809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 35 ⟨7, 61117, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35810. -/
noncomputable def v35810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 36 ⟨7, 61117, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35811. -/
noncomputable def v35811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 37 ⟨7, 61117, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35812. -/
noncomputable def v35812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 38 ⟨7, 61117, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35813. -/
noncomputable def v35813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 39 ⟨7, 61117, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35814. -/
noncomputable def v35814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 40 ⟨7, 61117, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35815. -/
noncomputable def v35815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 41 ⟨7, 61117, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35816. -/
noncomputable def v35816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 42 ⟨7, 61117, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35817. -/
noncomputable def v35817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 43 ⟨7, 61117, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35818. -/
noncomputable def v35818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 44 ⟨7, 61117, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35819. -/
noncomputable def v35819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 45 ⟨7, 61117, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35820. -/
noncomputable def v35820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 46 ⟨7, 61117, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35821. -/
noncomputable def v35821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 47 ⟨7, 61117, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35822. -/
noncomputable def v35822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 48 ⟨7, 61117, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35823. -/
noncomputable def v35823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 49 ⟨7, 61117, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35824. -/
noncomputable def v35824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61117 group7_61117_valid 50 ⟨7, 61117, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 61119. -/
noncomputable def group7Mask61119 : List PatternKey := [⟨7, 61119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61119, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61119, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119,
    0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 0, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 0, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 61119, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 2, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 61119, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61119, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119,
    3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 3, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 4, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61119, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 61119, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 4, 15, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 61119, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61119, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119,
    7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 9, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 9, 14, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩]
theorem group7_61119_valid : ∀ k ∈ group7Mask61119, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (61119 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 35825. -/
noncomputable def v35825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 0 ⟨7, 61119, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35826. -/
noncomputable def v35826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 1 ⟨7, 61119, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35827. -/
noncomputable def v35827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 2 ⟨7, 61119, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35828. -/
noncomputable def v35828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 3 ⟨7, 61119, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35829. -/
noncomputable def v35829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 4 ⟨7, 61119, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35830. -/
noncomputable def v35830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 5 ⟨7, 61119, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35831. -/
noncomputable def v35831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 6 ⟨7, 61119, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35832. -/
noncomputable def v35832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 7 ⟨7, 61119, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35833. -/
noncomputable def v35833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 8 ⟨7, 61119, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35834. -/
noncomputable def v35834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 9 ⟨7, 61119, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35835. -/
noncomputable def v35835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 10 ⟨7, 61119, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35836. -/
noncomputable def v35836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 11 ⟨7, 61119, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35837. -/
noncomputable def v35837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 12 ⟨7, 61119, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35838. -/
noncomputable def v35838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 13 ⟨7, 61119, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35839. -/
noncomputable def v35839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 14 ⟨7, 61119, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35840. -/
noncomputable def v35840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 15 ⟨7, 61119, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35841. -/
noncomputable def v35841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 16 ⟨7, 61119, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35842. -/
noncomputable def v35842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 17 ⟨7, 61119, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35843. -/
noncomputable def v35843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 18 ⟨7, 61119, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35844. -/
noncomputable def v35844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 19 ⟨7, 61119, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35845. -/
noncomputable def v35845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 20 ⟨7, 61119, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35846. -/
noncomputable def v35846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 21 ⟨7, 61119, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35847. -/
noncomputable def v35847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 22 ⟨7, 61119, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35848. -/
noncomputable def v35848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 23 ⟨7, 61119, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35849. -/
noncomputable def v35849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 24 ⟨7, 61119, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35850. -/
noncomputable def v35850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 25 ⟨7, 61119, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35851. -/
noncomputable def v35851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 26 ⟨7, 61119, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35852. -/
noncomputable def v35852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 27 ⟨7, 61119, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35853. -/
noncomputable def v35853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 28 ⟨7, 61119, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35854. -/
noncomputable def v35854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 29 ⟨7, 61119, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35855. -/
noncomputable def v35855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 30 ⟨7, 61119, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35856. -/
noncomputable def v35856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 31 ⟨7, 61119, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35857. -/
noncomputable def v35857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 32 ⟨7, 61119, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35858. -/
noncomputable def v35858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 33 ⟨7, 61119, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35859. -/
noncomputable def v35859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 34 ⟨7, 61119, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35860. -/
noncomputable def v35860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 35 ⟨7, 61119, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35861. -/
noncomputable def v35861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 36 ⟨7, 61119, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35862. -/
noncomputable def v35862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61119 group7_61119_valid 37 ⟨7, 61119, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 61175. -/
noncomputable def group7Mask61175 : List PatternKey := [⟨7, 61175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61175, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61175, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61175, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61175, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61175,
    0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61175, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61175, 2, 2,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61175, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61175, 2, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61175, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61175, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 61175, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61175, 4, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 61175, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61175, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61175, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61175, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_61175_valid : ∀ k ∈ group7Mask61175, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (61175 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 35863. -/
noncomputable def v35863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61175 group7_61175_valid 0 ⟨7, 61175, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35864. -/
noncomputable def v35864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61175 group7_61175_valid 1 ⟨7, 61175, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35865. -/
noncomputable def v35865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61175 group7_61175_valid 2 ⟨7, 61175, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35866. -/
noncomputable def v35866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61175 group7_61175_valid 3 ⟨7, 61175, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35867. -/
noncomputable def v35867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61175 group7_61175_valid 4 ⟨7, 61175, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35868. -/
noncomputable def v35868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61175 group7_61175_valid 5 ⟨7, 61175, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35869. -/
noncomputable def v35869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61175 group7_61175_valid 6 ⟨7, 61175, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35870. -/
noncomputable def v35870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61175 group7_61175_valid 7 ⟨7, 61175, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35871. -/
noncomputable def v35871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61175 group7_61175_valid 8 ⟨7, 61175, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35872. -/
noncomputable def v35872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61175 group7_61175_valid 9 ⟨7, 61175, 2, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35873. -/
noncomputable def v35873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61175 group7_61175_valid 10 ⟨7, 61175, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35874. -/
noncomputable def v35874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61175 group7_61175_valid 11 ⟨7, 61175, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35875. -/
noncomputable def v35875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61175 group7_61175_valid 12 ⟨7, 61175, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35876. -/
noncomputable def v35876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61175 group7_61175_valid 13 ⟨7, 61175, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35877. -/
noncomputable def v35877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61175 group7_61175_valid 14 ⟨7, 61175, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35878. -/
noncomputable def v35878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61175 group7_61175_valid 15 ⟨7, 61175, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35879. -/
noncomputable def v35879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61175 group7_61175_valid 16 ⟨7, 61175, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35880. -/
noncomputable def v35880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61175 group7_61175_valid 17 ⟨7, 61175, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 61176. -/
noncomputable def group7Mask61176 : List PatternKey := [⟨7, 61176, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61176, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61176, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61176, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61176, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61176,
    3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61176, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61176, 4, 5,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61176, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61176, 4, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61176, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61176, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 61176, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61176, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 61176, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61176, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61176, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61176, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61176,
    7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61176, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61176, 7, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61176, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61176, 9, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61176, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61176, 9, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 61176, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61176, 9, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 61176, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_61176_valid : ∀ k ∈ group7Mask61176, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (61176 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 35881. -/
noncomputable def v35881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61176 group7_61176_valid 0 ⟨7, 61176, 3, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35882. -/
noncomputable def v35882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61176 group7_61176_valid 1 ⟨7, 61176, 3, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35883. -/
noncomputable def v35883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61176 group7_61176_valid 2 ⟨7, 61176, 3, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35884. -/
noncomputable def v35884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61176 group7_61176_valid 3 ⟨7, 61176, 3, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35885. -/
noncomputable def v35885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61176 group7_61176_valid 4 ⟨7, 61176, 3, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35886. -/
noncomputable def v35886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61176 group7_61176_valid 5 ⟨7, 61176, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35887. -/
noncomputable def v35887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61176 group7_61176_valid 6 ⟨7, 61176, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35888. -/
noncomputable def v35888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61176 group7_61176_valid 7 ⟨7, 61176, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35889. -/
noncomputable def v35889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61176 group7_61176_valid 8 ⟨7, 61176, 4, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35890. -/
noncomputable def v35890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61176 group7_61176_valid 9 ⟨7, 61176, 4, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35891. -/
noncomputable def v35891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61176 group7_61176_valid 10 ⟨7, 61176, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35892. -/
noncomputable def v35892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61176 group7_61176_valid 11 ⟨7, 61176, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35893. -/
noncomputable def v35893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61176 group7_61176_valid 12 ⟨7, 61176, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35894. -/
noncomputable def v35894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61176 group7_61176_valid 13 ⟨7, 61176, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35895. -/
noncomputable def v35895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61176 group7_61176_valid 14 ⟨7, 61176, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35896. -/
noncomputable def v35896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61176 group7_61176_valid 15 ⟨7, 61176, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35897. -/
noncomputable def v35897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61176 group7_61176_valid 16 ⟨7, 61176, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35898. -/
noncomputable def v35898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61176 group7_61176_valid 17 ⟨7, 61176, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35899. -/
noncomputable def v35899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61176 group7_61176_valid 18 ⟨7, 61176, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35900. -/
noncomputable def v35900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61176 group7_61176_valid 19 ⟨7, 61176, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35901. -/
noncomputable def v35901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61176 group7_61176_valid 20 ⟨7, 61176, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35902. -/
noncomputable def v35902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61176 group7_61176_valid 21 ⟨7, 61176, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35903. -/
noncomputable def v35903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61176 group7_61176_valid 22 ⟨7, 61176, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35904. -/
noncomputable def v35904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61176 group7_61176_valid 23 ⟨7, 61176, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35905. -/
noncomputable def v35905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61176 group7_61176_valid 24 ⟨7, 61176, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35906. -/
noncomputable def v35906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61176 group7_61176_valid 25 ⟨7, 61176, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35907. -/
noncomputable def v35907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61176 group7_61176_valid 26 ⟨7, 61176, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35908. -/
noncomputable def v35908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61176 group7_61176_valid 27 ⟨7, 61176, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 61177. -/
noncomputable def group7Mask61177 : List PatternKey := [⟨7, 61177, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61177, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61177, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177,
    0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 0, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 3, 3, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61177, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 61177, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 61177, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61177, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177,
    4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 4, 7, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 4, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61177, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 61177, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 4, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 61177, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61177, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177,
    6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 7, 7,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 7, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61177, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 7, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 61177, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 9, 10, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 61177, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61177, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61177, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61177, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61177, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61177, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_61177_valid : ∀ k ∈ group7Mask61177, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (61177 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 35909. -/
noncomputable def v35909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 0 ⟨7, 61177, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35910. -/
noncomputable def v35910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 1 ⟨7, 61177, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35911. -/
noncomputable def v35911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 2 ⟨7, 61177, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35912. -/
noncomputable def v35912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 3 ⟨7, 61177, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35913. -/
noncomputable def v35913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 4 ⟨7, 61177, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35914. -/
noncomputable def v35914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 5 ⟨7, 61177, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35915. -/
noncomputable def v35915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 6 ⟨7, 61177, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35916. -/
noncomputable def v35916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 7 ⟨7, 61177, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35917. -/
noncomputable def v35917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 8 ⟨7, 61177, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35918. -/
noncomputable def v35918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 9 ⟨7, 61177, 3, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35919. -/
noncomputable def v35919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 10 ⟨7, 61177, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35920. -/
noncomputable def v35920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 11 ⟨7, 61177, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35921. -/
noncomputable def v35921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 12 ⟨7, 61177, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35922. -/
noncomputable def v35922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 13 ⟨7, 61177, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35923. -/
noncomputable def v35923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 14 ⟨7, 61177, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35924. -/
noncomputable def v35924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 15 ⟨7, 61177, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35925. -/
noncomputable def v35925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 16 ⟨7, 61177, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35926. -/
noncomputable def v35926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 17 ⟨7, 61177, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35927. -/
noncomputable def v35927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 18 ⟨7, 61177, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35928. -/
noncomputable def v35928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 19 ⟨7, 61177, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35929. -/
noncomputable def v35929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 20 ⟨7, 61177, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35930. -/
noncomputable def v35930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 21 ⟨7, 61177, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35931. -/
noncomputable def v35931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 22 ⟨7, 61177, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35932. -/
noncomputable def v35932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 23 ⟨7, 61177, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35933. -/
noncomputable def v35933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 24 ⟨7, 61177, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35934. -/
noncomputable def v35934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 25 ⟨7, 61177, 4, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35935. -/
noncomputable def v35935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 26 ⟨7, 61177, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35936. -/
noncomputable def v35936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 27 ⟨7, 61177, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35937. -/
noncomputable def v35937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 28 ⟨7, 61177, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35938. -/
noncomputable def v35938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 29 ⟨7, 61177, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35939. -/
noncomputable def v35939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 30 ⟨7, 61177, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35940. -/
noncomputable def v35940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 31 ⟨7, 61177, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35941. -/
noncomputable def v35941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 32 ⟨7, 61177, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35942. -/
noncomputable def v35942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 33 ⟨7, 61177, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35943. -/
noncomputable def v35943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 34 ⟨7, 61177, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35944. -/
noncomputable def v35944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 35 ⟨7, 61177, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35945. -/
noncomputable def v35945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 36 ⟨7, 61177, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35946. -/
noncomputable def v35946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 37 ⟨7, 61177, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35947. -/
noncomputable def v35947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 38 ⟨7, 61177, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35948. -/
noncomputable def v35948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 39 ⟨7, 61177, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35949. -/
noncomputable def v35949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 40 ⟨7, 61177, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35950. -/
noncomputable def v35950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 41 ⟨7, 61177, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35951. -/
noncomputable def v35951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 42 ⟨7, 61177, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35952. -/
noncomputable def v35952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 43 ⟨7, 61177, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35953. -/
noncomputable def v35953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 44 ⟨7, 61177, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35954. -/
noncomputable def v35954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 45 ⟨7, 61177, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35955. -/
noncomputable def v35955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 46 ⟨7, 61177, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35956. -/
noncomputable def v35956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 47 ⟨7, 61177, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35957. -/
noncomputable def v35957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 48 ⟨7, 61177, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35958. -/
noncomputable def v35958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 49 ⟨7, 61177, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35959. -/
noncomputable def v35959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61177 group7_61177_valid 50 ⟨7, 61177, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 61179. -/
noncomputable def group7Mask61179 : List PatternKey := [⟨7, 61179, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61179, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61179, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179,
    0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 0, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 0, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 61179, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 3, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 61179, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61179, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179,
    4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 4, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 4, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61179, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 61179, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 61179, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61179, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179,
    7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 9, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 9, 14, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩]
theorem group7_61179_valid : ∀ k ∈ group7Mask61179, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (61179 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 35960. -/
noncomputable def v35960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 0 ⟨7, 61179, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35961. -/
noncomputable def v35961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 1 ⟨7, 61179, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35962. -/
noncomputable def v35962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 2 ⟨7, 61179, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35963. -/
noncomputable def v35963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 3 ⟨7, 61179, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35964. -/
noncomputable def v35964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 4 ⟨7, 61179, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35965. -/
noncomputable def v35965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 5 ⟨7, 61179, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35966. -/
noncomputable def v35966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 6 ⟨7, 61179, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35967. -/
noncomputable def v35967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 7 ⟨7, 61179, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35968. -/
noncomputable def v35968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 8 ⟨7, 61179, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35969. -/
noncomputable def v35969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 9 ⟨7, 61179, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35970. -/
noncomputable def v35970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 10 ⟨7, 61179, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35971. -/
noncomputable def v35971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 11 ⟨7, 61179, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35972. -/
noncomputable def v35972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 12 ⟨7, 61179, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35973. -/
noncomputable def v35973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 13 ⟨7, 61179, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35974. -/
noncomputable def v35974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 14 ⟨7, 61179, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35975. -/
noncomputable def v35975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 15 ⟨7, 61179, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35976. -/
noncomputable def v35976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 16 ⟨7, 61179, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35977. -/
noncomputable def v35977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 17 ⟨7, 61179, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35978. -/
noncomputable def v35978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 18 ⟨7, 61179, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35979. -/
noncomputable def v35979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 19 ⟨7, 61179, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35980. -/
noncomputable def v35980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 20 ⟨7, 61179, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35981. -/
noncomputable def v35981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 21 ⟨7, 61179, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35982. -/
noncomputable def v35982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 22 ⟨7, 61179, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35983. -/
noncomputable def v35983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 23 ⟨7, 61179, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35984. -/
noncomputable def v35984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 24 ⟨7, 61179, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35985. -/
noncomputable def v35985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 25 ⟨7, 61179, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35986. -/
noncomputable def v35986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 26 ⟨7, 61179, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35987. -/
noncomputable def v35987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 27 ⟨7, 61179, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35988. -/
noncomputable def v35988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 28 ⟨7, 61179, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35989. -/
noncomputable def v35989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 29 ⟨7, 61179, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35990. -/
noncomputable def v35990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 30 ⟨7, 61179, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35991. -/
noncomputable def v35991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 31 ⟨7, 61179, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35992. -/
noncomputable def v35992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 32 ⟨7, 61179, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35993. -/
noncomputable def v35993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 33 ⟨7, 61179, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35994. -/
noncomputable def v35994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 34 ⟨7, 61179, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35995. -/
noncomputable def v35995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 35 ⟨7, 61179, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35996. -/
noncomputable def v35996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 36 ⟨7, 61179, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35997. -/
noncomputable def v35997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61179 group7_61179_valid 37 ⟨7, 61179, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 61180. -/
noncomputable def group7Mask61180 : List PatternKey := [⟨7, 61180, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61180, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61180, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180,
    2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 3, 3,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 3, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61180, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 61180, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 61180, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61180, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180,
    4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 6, 6,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 6, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61180, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 61180, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 7, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 61180, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61180, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61180, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180,
    9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_61180_valid : ∀ k ∈ group7Mask61180, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (61180 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 35998. -/
noncomputable def v35998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 0 ⟨7, 61180, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35999. -/
noncomputable def v35999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 1 ⟨7, 61180, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36000. -/
noncomputable def v36000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 2 ⟨7, 61180, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36001. -/
noncomputable def v36001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 3 ⟨7, 61180, 2, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36002. -/
noncomputable def v36002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 4 ⟨7, 61180, 2, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36003. -/
noncomputable def v36003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 5 ⟨7, 61180, 2, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36004. -/
noncomputable def v36004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 6 ⟨7, 61180, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36005. -/
noncomputable def v36005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 7 ⟨7, 61180, 3, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36006. -/
noncomputable def v36006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 8 ⟨7, 61180, 3, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36007. -/
noncomputable def v36007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 9 ⟨7, 61180, 3, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36008. -/
noncomputable def v36008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 10 ⟨7, 61180, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36009. -/
noncomputable def v36009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 11 ⟨7, 61180, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36010. -/
noncomputable def v36010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 12 ⟨7, 61180, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36011. -/
noncomputable def v36011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 13 ⟨7, 61180, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36012. -/
noncomputable def v36012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 14 ⟨7, 61180, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36013. -/
noncomputable def v36013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 15 ⟨7, 61180, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36014. -/
noncomputable def v36014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 16 ⟨7, 61180, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36015. -/
noncomputable def v36015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 17 ⟨7, 61180, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36016. -/
noncomputable def v36016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 18 ⟨7, 61180, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36017. -/
noncomputable def v36017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 19 ⟨7, 61180, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36018. -/
noncomputable def v36018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 20 ⟨7, 61180, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36019. -/
noncomputable def v36019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 21 ⟨7, 61180, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36020. -/
noncomputable def v36020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 22 ⟨7, 61180, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36021. -/
noncomputable def v36021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 23 ⟨7, 61180, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36022. -/
noncomputable def v36022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 24 ⟨7, 61180, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36023. -/
noncomputable def v36023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 25 ⟨7, 61180, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36024. -/
noncomputable def v36024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 26 ⟨7, 61180, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36025. -/
noncomputable def v36025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 27 ⟨7, 61180, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36026. -/
noncomputable def v36026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 28 ⟨7, 61180, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36027. -/
noncomputable def v36027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 29 ⟨7, 61180, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36028. -/
noncomputable def v36028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 30 ⟨7, 61180, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36029. -/
noncomputable def v36029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 31 ⟨7, 61180, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36030. -/
noncomputable def v36030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 32 ⟨7, 61180, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36031. -/
noncomputable def v36031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 33 ⟨7, 61180, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36032. -/
noncomputable def v36032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61180 group7_61180_valid 34 ⟨7, 61180, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 61181. -/
noncomputable def group7Mask61181 : List PatternKey := [⟨7, 61181, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61181, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61181, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181,
    0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 0, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 0, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 61181, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 2, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 61181, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61181, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181,
    2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 3, 4,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 3, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61181, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 61181, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 3, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 61181, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61181, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181,
    4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 4, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 4, 14, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 6, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 61181, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 6, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 61181, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61181, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61181, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181,
    7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 9, 9,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 9, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 9, 14, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 61181, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 61181, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 11, 15, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 61181, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 61181, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_61181_valid : ∀ k ∈ group7Mask61181, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (61181 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 36033. -/
noncomputable def v36033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 0 ⟨7, 61181, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36034. -/
noncomputable def v36034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 1 ⟨7, 61181, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36035. -/
noncomputable def v36035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 2 ⟨7, 61181, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36036. -/
noncomputable def v36036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 3 ⟨7, 61181, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36037. -/
noncomputable def v36037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 4 ⟨7, 61181, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36038. -/
noncomputable def v36038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 5 ⟨7, 61181, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36039. -/
noncomputable def v36039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 6 ⟨7, 61181, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36040. -/
noncomputable def v36040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 7 ⟨7, 61181, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36041. -/
noncomputable def v36041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 8 ⟨7, 61181, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36042. -/
noncomputable def v36042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 9 ⟨7, 61181, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36043. -/
noncomputable def v36043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 10 ⟨7, 61181, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36044. -/
noncomputable def v36044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 11 ⟨7, 61181, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36045. -/
noncomputable def v36045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 12 ⟨7, 61181, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36046. -/
noncomputable def v36046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 13 ⟨7, 61181, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36047. -/
noncomputable def v36047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 14 ⟨7, 61181, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36048. -/
noncomputable def v36048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 15 ⟨7, 61181, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36049. -/
noncomputable def v36049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 16 ⟨7, 61181, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36050. -/
noncomputable def v36050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 17 ⟨7, 61181, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36051. -/
noncomputable def v36051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 18 ⟨7, 61181, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36052. -/
noncomputable def v36052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 19 ⟨7, 61181, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36053. -/
noncomputable def v36053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 20 ⟨7, 61181, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36054. -/
noncomputable def v36054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 21 ⟨7, 61181, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36055. -/
noncomputable def v36055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 22 ⟨7, 61181, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36056. -/
noncomputable def v36056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 23 ⟨7, 61181, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36057. -/
noncomputable def v36057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 24 ⟨7, 61181, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36058. -/
noncomputable def v36058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 25 ⟨7, 61181, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36059. -/
noncomputable def v36059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 26 ⟨7, 61181, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36060. -/
noncomputable def v36060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 27 ⟨7, 61181, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36061. -/
noncomputable def v36061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 28 ⟨7, 61181, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36062. -/
noncomputable def v36062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 29 ⟨7, 61181, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36063. -/
noncomputable def v36063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 30 ⟨7, 61181, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36064. -/
noncomputable def v36064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 31 ⟨7, 61181, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36065. -/
noncomputable def v36065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 32 ⟨7, 61181, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36066. -/
noncomputable def v36066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 33 ⟨7, 61181, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36067. -/
noncomputable def v36067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 34 ⟨7, 61181, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36068. -/
noncomputable def v36068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 35 ⟨7, 61181, 4, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36069. -/
noncomputable def v36069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 36 ⟨7, 61181, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36070. -/
noncomputable def v36070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 37 ⟨7, 61181, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36071. -/
noncomputable def v36071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 38 ⟨7, 61181, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36072. -/
noncomputable def v36072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 39 ⟨7, 61181, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36073. -/
noncomputable def v36073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 40 ⟨7, 61181, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36074. -/
noncomputable def v36074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 41 ⟨7, 61181, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36075. -/
noncomputable def v36075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 42 ⟨7, 61181, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36076. -/
noncomputable def v36076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 43 ⟨7, 61181, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36077. -/
noncomputable def v36077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 44 ⟨7, 61181, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36078. -/
noncomputable def v36078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 45 ⟨7, 61181, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36079. -/
noncomputable def v36079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 46 ⟨7, 61181, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36080. -/
noncomputable def v36080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 47 ⟨7, 61181, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36081. -/
noncomputable def v36081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 48 ⟨7, 61181, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36082. -/
noncomputable def v36082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 49 ⟨7, 61181, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36083. -/
noncomputable def v36083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 50 ⟨7, 61181, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36084. -/
noncomputable def v36084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 51 ⟨7, 61181, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36085. -/
noncomputable def v36085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 52 ⟨7, 61181, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36086. -/
noncomputable def v36086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 53 ⟨7, 61181, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36087. -/
noncomputable def v36087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 54 ⟨7, 61181, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36088. -/
noncomputable def v36088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 55 ⟨7, 61181, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36089. -/
noncomputable def v36089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 56 ⟨7, 61181, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36090. -/
noncomputable def v36090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 57 ⟨7, 61181, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36091. -/
noncomputable def v36091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 58 ⟨7, 61181, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36092. -/
noncomputable def v36092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 59 ⟨7, 61181, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36093. -/
noncomputable def v36093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61181 group7_61181_valid 60 ⟨7, 61181, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 61183. -/
noncomputable def group7Mask61183 : List PatternKey := [⟨7, 61183, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61183, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61183, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183,
    0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 0, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 0, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61183, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 61183, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 2, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 61183, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61183, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183,
    3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 3, 6, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 3, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 61183, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 61183, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 61183, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61183, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183,
    6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 6, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 7, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61183, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 7, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 61183, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 7, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 61183, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61183, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61183, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_61183_valid : ∀ k ∈ group7Mask61183, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (61183 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 36094. -/
noncomputable def v36094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 0 ⟨7, 61183, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36095. -/
noncomputable def v36095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 1 ⟨7, 61183, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36096. -/
noncomputable def v36096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 2 ⟨7, 61183, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36097. -/
noncomputable def v36097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 3 ⟨7, 61183, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36098. -/
noncomputable def v36098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 4 ⟨7, 61183, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36099. -/
noncomputable def v36099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 5 ⟨7, 61183, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36100. -/
noncomputable def v36100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 6 ⟨7, 61183, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36101. -/
noncomputable def v36101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 7 ⟨7, 61183, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36102. -/
noncomputable def v36102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 8 ⟨7, 61183, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36103. -/
noncomputable def v36103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 9 ⟨7, 61183, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36104. -/
noncomputable def v36104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 10 ⟨7, 61183, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36105. -/
noncomputable def v36105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 11 ⟨7, 61183, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36106. -/
noncomputable def v36106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 12 ⟨7, 61183, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36107. -/
noncomputable def v36107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 13 ⟨7, 61183, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36108. -/
noncomputable def v36108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 14 ⟨7, 61183, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36109. -/
noncomputable def v36109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 15 ⟨7, 61183, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36110. -/
noncomputable def v36110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 16 ⟨7, 61183, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36111. -/
noncomputable def v36111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 17 ⟨7, 61183, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36112. -/
noncomputable def v36112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 18 ⟨7, 61183, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36113. -/
noncomputable def v36113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 19 ⟨7, 61183, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36114. -/
noncomputable def v36114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 20 ⟨7, 61183, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36115. -/
noncomputable def v36115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 21 ⟨7, 61183, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36116. -/
noncomputable def v36116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 22 ⟨7, 61183, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36117. -/
noncomputable def v36117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 23 ⟨7, 61183, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36118. -/
noncomputable def v36118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 24 ⟨7, 61183, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36119. -/
noncomputable def v36119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 25 ⟨7, 61183, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36120. -/
noncomputable def v36120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 26 ⟨7, 61183, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36121. -/
noncomputable def v36121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 27 ⟨7, 61183, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36122. -/
noncomputable def v36122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 28 ⟨7, 61183, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36123. -/
noncomputable def v36123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 29 ⟨7, 61183, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36124. -/
noncomputable def v36124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 30 ⟨7, 61183, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36125. -/
noncomputable def v36125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 31 ⟨7, 61183, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36126. -/
noncomputable def v36126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 32 ⟨7, 61183, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36127. -/
noncomputable def v36127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 33 ⟨7, 61183, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36128. -/
noncomputable def v36128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 34 ⟨7, 61183, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36129. -/
noncomputable def v36129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 35 ⟨7, 61183, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36130. -/
noncomputable def v36130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 36 ⟨7, 61183, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36131. -/
noncomputable def v36131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 37 ⟨7, 61183, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36132. -/
noncomputable def v36132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 38 ⟨7, 61183, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36133. -/
noncomputable def v36133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 39 ⟨7, 61183, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36134. -/
noncomputable def v36134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 40 ⟨7, 61183, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36135. -/
noncomputable def v36135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 41 ⟨7, 61183, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36136. -/
noncomputable def v36136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 42 ⟨7, 61183, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36137. -/
noncomputable def v36137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 43 ⟨7, 61183, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36138. -/
noncomputable def v36138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 44 ⟨7, 61183, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36139. -/
noncomputable def v36139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61183 group7_61183_valid 45 ⟨7, 61183, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 61244. -/
noncomputable def group7Mask61244 : List PatternKey := [⟨7, 61244, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61244, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61244, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244,
    2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 2, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 4, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61244, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 61244, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 4, 15, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 61244, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61244, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244,
    8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 9, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 9, 14, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩]
theorem group7_61244_valid : ∀ k ∈ group7Mask61244, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (61244 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 36140. -/
noncomputable def v36140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61244 group7_61244_valid 0 ⟨7, 61244, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36141. -/
noncomputable def v36141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61244 group7_61244_valid 1 ⟨7, 61244, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36142. -/
noncomputable def v36142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61244 group7_61244_valid 2 ⟨7, 61244, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36143. -/
noncomputable def v36143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61244 group7_61244_valid 3 ⟨7, 61244, 2, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36144. -/
noncomputable def v36144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61244 group7_61244_valid 4 ⟨7, 61244, 2, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36145. -/
noncomputable def v36145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61244 group7_61244_valid 5 ⟨7, 61244, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36146. -/
noncomputable def v36146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61244 group7_61244_valid 6 ⟨7, 61244, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36147. -/
noncomputable def v36147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61244 group7_61244_valid 7 ⟨7, 61244, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36148. -/
noncomputable def v36148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61244 group7_61244_valid 8 ⟨7, 61244, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36149. -/
noncomputable def v36149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61244 group7_61244_valid 9 ⟨7, 61244, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36150. -/
noncomputable def v36150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61244 group7_61244_valid 10 ⟨7, 61244, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36151. -/
noncomputable def v36151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61244 group7_61244_valid 11 ⟨7, 61244, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36152. -/
noncomputable def v36152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61244 group7_61244_valid 12 ⟨7, 61244, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36153. -/
noncomputable def v36153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61244 group7_61244_valid 13 ⟨7, 61244, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36154. -/
noncomputable def v36154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61244 group7_61244_valid 14 ⟨7, 61244, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36155. -/
noncomputable def v36155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61244 group7_61244_valid 15 ⟨7, 61244, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36156. -/
noncomputable def v36156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61244 group7_61244_valid 16 ⟨7, 61244, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36157. -/
noncomputable def v36157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61244 group7_61244_valid 17 ⟨7, 61244, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36158. -/
noncomputable def v36158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61244 group7_61244_valid 18 ⟨7, 61244, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36159. -/
noncomputable def v36159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61244 group7_61244_valid 19 ⟨7, 61244, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36160. -/
noncomputable def v36160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61244 group7_61244_valid 20 ⟨7, 61244, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36161. -/
noncomputable def v36161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61244 group7_61244_valid 21 ⟨7, 61244, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36162. -/
noncomputable def v36162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61244 group7_61244_valid 22 ⟨7, 61244, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36163. -/
noncomputable def v36163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61244 group7_61244_valid 23 ⟨7, 61244, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36164. -/
noncomputable def v36164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61244 group7_61244_valid 24 ⟨7, 61244, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 61245. -/
noncomputable def group7Mask61245 : List PatternKey := [⟨7, 61245, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61245, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61245, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245,
    0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 0, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 2, 2, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61245, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 61245, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 61245, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61245, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245,
    3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 3, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 3, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61245, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 61245, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 4, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 61245, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61245, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245,
    4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 8, 8,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 8, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61245, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 61245, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 9, 10, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 61245, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61245, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61245, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61245, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61245, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61245, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_61245_valid : ∀ k ∈ group7Mask61245, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (61245 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 36165. -/
noncomputable def v36165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 0 ⟨7, 61245, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36166. -/
noncomputable def v36166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 1 ⟨7, 61245, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36167. -/
noncomputable def v36167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 2 ⟨7, 61245, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36168. -/
noncomputable def v36168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 3 ⟨7, 61245, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36169. -/
noncomputable def v36169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 4 ⟨7, 61245, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36170. -/
noncomputable def v36170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 5 ⟨7, 61245, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36171. -/
noncomputable def v36171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 6 ⟨7, 61245, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36172. -/
noncomputable def v36172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 7 ⟨7, 61245, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36173. -/
noncomputable def v36173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 8 ⟨7, 61245, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36174. -/
noncomputable def v36174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 9 ⟨7, 61245, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36175. -/
noncomputable def v36175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 10 ⟨7, 61245, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36176. -/
noncomputable def v36176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 11 ⟨7, 61245, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36177. -/
noncomputable def v36177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 12 ⟨7, 61245, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36178. -/
noncomputable def v36178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 13 ⟨7, 61245, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36179. -/
noncomputable def v36179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 14 ⟨7, 61245, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36180. -/
noncomputable def v36180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 15 ⟨7, 61245, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36181. -/
noncomputable def v36181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 16 ⟨7, 61245, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36182. -/
noncomputable def v36182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 17 ⟨7, 61245, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36183. -/
noncomputable def v36183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 18 ⟨7, 61245, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36184. -/
noncomputable def v36184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 19 ⟨7, 61245, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36185. -/
noncomputable def v36185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 20 ⟨7, 61245, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36186. -/
noncomputable def v36186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 21 ⟨7, 61245, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36187. -/
noncomputable def v36187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 22 ⟨7, 61245, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36188. -/
noncomputable def v36188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 23 ⟨7, 61245, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36189. -/
noncomputable def v36189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 24 ⟨7, 61245, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36190. -/
noncomputable def v36190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 25 ⟨7, 61245, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36191. -/
noncomputable def v36191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 26 ⟨7, 61245, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36192. -/
noncomputable def v36192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 27 ⟨7, 61245, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36193. -/
noncomputable def v36193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 28 ⟨7, 61245, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36194. -/
noncomputable def v36194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 29 ⟨7, 61245, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36195. -/
noncomputable def v36195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 30 ⟨7, 61245, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36196. -/
noncomputable def v36196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 31 ⟨7, 61245, 4, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36197. -/
noncomputable def v36197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 32 ⟨7, 61245, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36198. -/
noncomputable def v36198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 33 ⟨7, 61245, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36199. -/
noncomputable def v36199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 34 ⟨7, 61245, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36200. -/
noncomputable def v36200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 35 ⟨7, 61245, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36201. -/
noncomputable def v36201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 36 ⟨7, 61245, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36202. -/
noncomputable def v36202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 37 ⟨7, 61245, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36203. -/
noncomputable def v36203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 38 ⟨7, 61245, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36204. -/
noncomputable def v36204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 39 ⟨7, 61245, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36205. -/
noncomputable def v36205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 40 ⟨7, 61245, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36206. -/
noncomputable def v36206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 41 ⟨7, 61245, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36207. -/
noncomputable def v36207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 42 ⟨7, 61245, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36208. -/
noncomputable def v36208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 43 ⟨7, 61245, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36209. -/
noncomputable def v36209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 44 ⟨7, 61245, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36210. -/
noncomputable def v36210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 45 ⟨7, 61245, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36211. -/
noncomputable def v36211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 46 ⟨7, 61245, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36212. -/
noncomputable def v36212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 47 ⟨7, 61245, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36213. -/
noncomputable def v36213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 48 ⟨7, 61245, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36214. -/
noncomputable def v36214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 49 ⟨7, 61245, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36215. -/
noncomputable def v36215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61245 group7_61245_valid 50 ⟨7, 61245, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 61247. -/
noncomputable def group7Mask61247 : List PatternKey := [⟨7, 61247, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61247, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61247, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247,
    0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 0, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 0, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 61247, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 2, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 61247, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61247, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247,
    4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 4, 8, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 4, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61247, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 61247, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 8, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 61247, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61247, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61247, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247,
    9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_61247_valid : ∀ k ∈ group7Mask61247, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (61247 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 36216. -/
noncomputable def v36216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 0 ⟨7, 61247, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36217. -/
noncomputable def v36217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 1 ⟨7, 61247, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36218. -/
noncomputable def v36218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 2 ⟨7, 61247, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36219. -/
noncomputable def v36219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 3 ⟨7, 61247, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36220. -/
noncomputable def v36220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 4 ⟨7, 61247, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36221. -/
noncomputable def v36221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 5 ⟨7, 61247, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36222. -/
noncomputable def v36222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 6 ⟨7, 61247, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36223. -/
noncomputable def v36223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 7 ⟨7, 61247, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36224. -/
noncomputable def v36224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 8 ⟨7, 61247, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36225. -/
noncomputable def v36225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 9 ⟨7, 61247, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36226. -/
noncomputable def v36226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 10 ⟨7, 61247, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36227. -/
noncomputable def v36227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 11 ⟨7, 61247, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36228. -/
noncomputable def v36228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 12 ⟨7, 61247, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36229. -/
noncomputable def v36229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 13 ⟨7, 61247, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36230. -/
noncomputable def v36230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 14 ⟨7, 61247, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36231. -/
noncomputable def v36231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 15 ⟨7, 61247, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36232. -/
noncomputable def v36232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 16 ⟨7, 61247, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36233. -/
noncomputable def v36233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 17 ⟨7, 61247, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36234. -/
noncomputable def v36234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 18 ⟨7, 61247, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36235. -/
noncomputable def v36235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 19 ⟨7, 61247, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36236. -/
noncomputable def v36236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 20 ⟨7, 61247, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36237. -/
noncomputable def v36237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 21 ⟨7, 61247, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36238. -/
noncomputable def v36238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 22 ⟨7, 61247, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36239. -/
noncomputable def v36239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 23 ⟨7, 61247, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36240. -/
noncomputable def v36240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 24 ⟨7, 61247, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36241. -/
noncomputable def v36241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 25 ⟨7, 61247, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36242. -/
noncomputable def v36242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 26 ⟨7, 61247, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36243. -/
noncomputable def v36243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 27 ⟨7, 61247, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36244. -/
noncomputable def v36244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 28 ⟨7, 61247, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36245. -/
noncomputable def v36245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 29 ⟨7, 61247, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36246. -/
noncomputable def v36246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 30 ⟨7, 61247, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36247. -/
noncomputable def v36247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 31 ⟨7, 61247, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36248. -/
noncomputable def v36248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 32 ⟨7, 61247, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36249. -/
noncomputable def v36249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 33 ⟨7, 61247, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36250. -/
noncomputable def v36250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61247 group7_61247_valid 34 ⟨7, 61247, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 61308. -/
noncomputable def group7Mask61308 : List PatternKey := [⟨7, 61308, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61308, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61308, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308,
    2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 2, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 4, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61308, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 61308, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 61308, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61308, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308,
    6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 8, 8,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 8, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61308, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 9, 10, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 61308, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61308, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_61308_valid : ∀ k ∈ group7Mask61308, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (61308 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 36251. -/
noncomputable def v36251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61308 group7_61308_valid 0 ⟨7, 61308, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36252. -/
noncomputable def v36252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61308 group7_61308_valid 1 ⟨7, 61308, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36253. -/
noncomputable def v36253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61308 group7_61308_valid 2 ⟨7, 61308, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36254. -/
noncomputable def v36254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61308 group7_61308_valid 3 ⟨7, 61308, 2, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36255. -/
noncomputable def v36255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61308 group7_61308_valid 4 ⟨7, 61308, 2, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36256. -/
noncomputable def v36256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61308 group7_61308_valid 5 ⟨7, 61308, 2, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36257. -/
noncomputable def v36257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61308 group7_61308_valid 6 ⟨7, 61308, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36258. -/
noncomputable def v36258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61308 group7_61308_valid 7 ⟨7, 61308, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36259. -/
noncomputable def v36259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61308 group7_61308_valid 8 ⟨7, 61308, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36260. -/
noncomputable def v36260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61308 group7_61308_valid 9 ⟨7, 61308, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36261. -/
noncomputable def v36261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61308 group7_61308_valid 10 ⟨7, 61308, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36262. -/
noncomputable def v36262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61308 group7_61308_valid 11 ⟨7, 61308, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36263. -/
noncomputable def v36263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61308 group7_61308_valid 12 ⟨7, 61308, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36264. -/
noncomputable def v36264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61308 group7_61308_valid 13 ⟨7, 61308, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36265. -/
noncomputable def v36265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61308 group7_61308_valid 14 ⟨7, 61308, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36266. -/
noncomputable def v36266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61308 group7_61308_valid 15 ⟨7, 61308, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36267. -/
noncomputable def v36267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61308 group7_61308_valid 16 ⟨7, 61308, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36268. -/
noncomputable def v36268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61308 group7_61308_valid 17 ⟨7, 61308, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36269. -/
noncomputable def v36269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61308 group7_61308_valid 18 ⟨7, 61308, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36270. -/
noncomputable def v36270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61308 group7_61308_valid 19 ⟨7, 61308, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36271. -/
noncomputable def v36271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61308 group7_61308_valid 20 ⟨7, 61308, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36272. -/
noncomputable def v36272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61308 group7_61308_valid 21 ⟨7, 61308, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36273. -/
noncomputable def v36273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61308 group7_61308_valid 22 ⟨7, 61308, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36274. -/
noncomputable def v36274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61308 group7_61308_valid 23 ⟨7, 61308, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36275. -/
noncomputable def v36275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61308 group7_61308_valid 24 ⟨7, 61308, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36276. -/
noncomputable def v36276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61308 group7_61308_valid 25 ⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36277. -/
noncomputable def v36277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61308 group7_61308_valid 26 ⟨7, 61308, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36278. -/
noncomputable def v36278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61308 group7_61308_valid 27 ⟨7, 61308, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36279. -/
noncomputable def v36279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61308 group7_61308_valid 28 ⟨7, 61308, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36280. -/
noncomputable def v36280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61308 group7_61308_valid 29 ⟨7, 61308, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36281. -/
noncomputable def v36281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61308 group7_61308_valid 30 ⟨7, 61308, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 61309. -/
noncomputable def group7Mask61309 : List PatternKey := [⟨7, 61309, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61309, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61309, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309,
    0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 0, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 0, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 61309, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 2, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 61309, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61309, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309,
    2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 3, 4,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 3, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61309, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 61309, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 3, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 61309, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61309, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309,
    4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 4, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 4, 14, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 6, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 61309, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 6, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 61309, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61309, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61309, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309,
    8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 9, 9,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 9, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 9, 14, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 61309, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 61309, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 11, 15, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 61309, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 61309, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_61309_valid : ∀ k ∈ group7Mask61309, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (61309 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 36282. -/
noncomputable def v36282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 0 ⟨7, 61309, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36283. -/
noncomputable def v36283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 1 ⟨7, 61309, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36284. -/
noncomputable def v36284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 2 ⟨7, 61309, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36285. -/
noncomputable def v36285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 3 ⟨7, 61309, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36286. -/
noncomputable def v36286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 4 ⟨7, 61309, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36287. -/
noncomputable def v36287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 5 ⟨7, 61309, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36288. -/
noncomputable def v36288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 6 ⟨7, 61309, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36289. -/
noncomputable def v36289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 7 ⟨7, 61309, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36290. -/
noncomputable def v36290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 8 ⟨7, 61309, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36291. -/
noncomputable def v36291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 9 ⟨7, 61309, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36292. -/
noncomputable def v36292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 10 ⟨7, 61309, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36293. -/
noncomputable def v36293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 11 ⟨7, 61309, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36294. -/
noncomputable def v36294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 12 ⟨7, 61309, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36295. -/
noncomputable def v36295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 13 ⟨7, 61309, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36296. -/
noncomputable def v36296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 14 ⟨7, 61309, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36297. -/
noncomputable def v36297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 15 ⟨7, 61309, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36298. -/
noncomputable def v36298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 16 ⟨7, 61309, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36299. -/
noncomputable def v36299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 17 ⟨7, 61309, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36300. -/
noncomputable def v36300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 18 ⟨7, 61309, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36301. -/
noncomputable def v36301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 19 ⟨7, 61309, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36302. -/
noncomputable def v36302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 20 ⟨7, 61309, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36303. -/
noncomputable def v36303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 21 ⟨7, 61309, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36304. -/
noncomputable def v36304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 22 ⟨7, 61309, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36305. -/
noncomputable def v36305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 23 ⟨7, 61309, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36306. -/
noncomputable def v36306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 24 ⟨7, 61309, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36307. -/
noncomputable def v36307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 25 ⟨7, 61309, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36308. -/
noncomputable def v36308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 26 ⟨7, 61309, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36309. -/
noncomputable def v36309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 27 ⟨7, 61309, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36310. -/
noncomputable def v36310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 28 ⟨7, 61309, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36311. -/
noncomputable def v36311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 29 ⟨7, 61309, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36312. -/
noncomputable def v36312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 30 ⟨7, 61309, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36313. -/
noncomputable def v36313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 31 ⟨7, 61309, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36314. -/
noncomputable def v36314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 32 ⟨7, 61309, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36315. -/
noncomputable def v36315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 33 ⟨7, 61309, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36316. -/
noncomputable def v36316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 34 ⟨7, 61309, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36317. -/
noncomputable def v36317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 35 ⟨7, 61309, 4, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36318. -/
noncomputable def v36318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 36 ⟨7, 61309, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36319. -/
noncomputable def v36319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 37 ⟨7, 61309, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36320. -/
noncomputable def v36320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 38 ⟨7, 61309, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36321. -/
noncomputable def v36321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 39 ⟨7, 61309, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36322. -/
noncomputable def v36322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 40 ⟨7, 61309, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36323. -/
noncomputable def v36323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 41 ⟨7, 61309, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36324. -/
noncomputable def v36324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 42 ⟨7, 61309, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36325. -/
noncomputable def v36325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 43 ⟨7, 61309, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36326. -/
noncomputable def v36326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 44 ⟨7, 61309, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36327. -/
noncomputable def v36327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 45 ⟨7, 61309, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36328. -/
noncomputable def v36328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 46 ⟨7, 61309, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36329. -/
noncomputable def v36329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 47 ⟨7, 61309, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36330. -/
noncomputable def v36330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 48 ⟨7, 61309, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36331. -/
noncomputable def v36331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 49 ⟨7, 61309, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36332. -/
noncomputable def v36332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 50 ⟨7, 61309, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36333. -/
noncomputable def v36333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 51 ⟨7, 61309, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36334. -/
noncomputable def v36334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 52 ⟨7, 61309, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36335. -/
noncomputable def v36335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 53 ⟨7, 61309, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36336. -/
noncomputable def v36336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 54 ⟨7, 61309, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36337. -/
noncomputable def v36337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 55 ⟨7, 61309, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36338. -/
noncomputable def v36338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 56 ⟨7, 61309, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36339. -/
noncomputable def v36339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 57 ⟨7, 61309, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36340. -/
noncomputable def v36340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 58 ⟨7, 61309, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36341. -/
noncomputable def v36341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 59 ⟨7, 61309, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36342. -/
noncomputable def v36342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61309 group7_61309_valid 60 ⟨7, 61309, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 61311. -/
noncomputable def group7Mask61311 : List PatternKey := [⟨7, 61311, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61311, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61311, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311,
    0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 0, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 0, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61311, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 61311, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 2, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 61311, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61311, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311,
    2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 4, 4,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 4, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61311, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 61311, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 4, 15, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 61311, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61311, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311,
    8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 8, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 8, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 9, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 61311, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 61311, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 15, 15, #[0, 0, 0, 0, 0, 0, 0]
    ⟩]
theorem group7_61311_valid : ∀ k ∈ group7Mask61311, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (61311 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 36343. -/
noncomputable def v36343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 0 ⟨7, 61311, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36344. -/
noncomputable def v36344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 1 ⟨7, 61311, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36345. -/
noncomputable def v36345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 2 ⟨7, 61311, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36346. -/
noncomputable def v36346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 3 ⟨7, 61311, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36347. -/
noncomputable def v36347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 4 ⟨7, 61311, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36348. -/
noncomputable def v36348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 5 ⟨7, 61311, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36349. -/
noncomputable def v36349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 6 ⟨7, 61311, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36350. -/
noncomputable def v36350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 7 ⟨7, 61311, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36351. -/
noncomputable def v36351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 8 ⟨7, 61311, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36352. -/
noncomputable def v36352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 9 ⟨7, 61311, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36353. -/
noncomputable def v36353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 10 ⟨7, 61311, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36354. -/
noncomputable def v36354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 11 ⟨7, 61311, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36355. -/
noncomputable def v36355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 12 ⟨7, 61311, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36356. -/
noncomputable def v36356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 13 ⟨7, 61311, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36357. -/
noncomputable def v36357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 14 ⟨7, 61311, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36358. -/
noncomputable def v36358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 15 ⟨7, 61311, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36359. -/
noncomputable def v36359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 16 ⟨7, 61311, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36360. -/
noncomputable def v36360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 17 ⟨7, 61311, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36361. -/
noncomputable def v36361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 18 ⟨7, 61311, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36362. -/
noncomputable def v36362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 19 ⟨7, 61311, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36363. -/
noncomputable def v36363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 20 ⟨7, 61311, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36364. -/
noncomputable def v36364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 21 ⟨7, 61311, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36365. -/
noncomputable def v36365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 22 ⟨7, 61311, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36366. -/
noncomputable def v36366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 23 ⟨7, 61311, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36367. -/
noncomputable def v36367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 24 ⟨7, 61311, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36368. -/
noncomputable def v36368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 25 ⟨7, 61311, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36369. -/
noncomputable def v36369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 26 ⟨7, 61311, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36370. -/
noncomputable def v36370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 27 ⟨7, 61311, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36371. -/
noncomputable def v36371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 28 ⟨7, 61311, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36372. -/
noncomputable def v36372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 29 ⟨7, 61311, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36373. -/
noncomputable def v36373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 30 ⟨7, 61311, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36374. -/
noncomputable def v36374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 31 ⟨7, 61311, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36375. -/
noncomputable def v36375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 32 ⟨7, 61311, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36376. -/
noncomputable def v36376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 33 ⟨7, 61311, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36377. -/
noncomputable def v36377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 34 ⟨7, 61311, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36378. -/
noncomputable def v36378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 35 ⟨7, 61311, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36379. -/
noncomputable def v36379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 36 ⟨7, 61311, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36380. -/
noncomputable def v36380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 37 ⟨7, 61311, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36381. -/
noncomputable def v36381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 38 ⟨7, 61311, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36382. -/
noncomputable def v36382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 39 ⟨7, 61311, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36383. -/
noncomputable def v36383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 40 ⟨7, 61311, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36384. -/
noncomputable def v36384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61311 group7_61311_valid 41 ⟨7, 61311, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 61372. -/
noncomputable def group7Mask61372 : List PatternKey := [⟨7, 61372, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61372, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61372, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372,
    2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 2, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 3, 3, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61372, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 61372, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 61372, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61372, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372,
    4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 4, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 4, 14, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 11, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 61372, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 61372, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 61372, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 15, 15, #[0, 0, 0, 0, 0, 0, 0
    ]⟩]
theorem group7_61372_valid : ∀ k ∈ group7Mask61372, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (61372 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 36385. -/
noncomputable def v36385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61372 group7_61372_valid 0 ⟨7, 61372, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36386. -/
noncomputable def v36386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61372 group7_61372_valid 1 ⟨7, 61372, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36387. -/
noncomputable def v36387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61372 group7_61372_valid 2 ⟨7, 61372, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36388. -/
noncomputable def v36388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61372 group7_61372_valid 3 ⟨7, 61372, 2, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36389. -/
noncomputable def v36389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61372 group7_61372_valid 4 ⟨7, 61372, 2, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36390. -/
noncomputable def v36390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61372 group7_61372_valid 5 ⟨7, 61372, 2, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36391. -/
noncomputable def v36391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61372 group7_61372_valid 6 ⟨7, 61372, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36392. -/
noncomputable def v36392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61372 group7_61372_valid 7 ⟨7, 61372, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36393. -/
noncomputable def v36393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61372 group7_61372_valid 8 ⟨7, 61372, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36394. -/
noncomputable def v36394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61372 group7_61372_valid 9 ⟨7, 61372, 3, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36395. -/
noncomputable def v36395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61372 group7_61372_valid 10 ⟨7, 61372, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36396. -/
noncomputable def v36396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61372 group7_61372_valid 11 ⟨7, 61372, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36397. -/
noncomputable def v36397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61372 group7_61372_valid 12 ⟨7, 61372, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36398. -/
noncomputable def v36398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61372 group7_61372_valid 13 ⟨7, 61372, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36399. -/
noncomputable def v36399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61372 group7_61372_valid 14 ⟨7, 61372, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36400. -/
noncomputable def v36400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61372 group7_61372_valid 15 ⟨7, 61372, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36401. -/
noncomputable def v36401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61372 group7_61372_valid 16 ⟨7, 61372, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36402. -/
noncomputable def v36402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61372 group7_61372_valid 17 ⟨7, 61372, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36403. -/
noncomputable def v36403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61372 group7_61372_valid 18 ⟨7, 61372, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36404. -/
noncomputable def v36404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61372 group7_61372_valid 19 ⟨7, 61372, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36405. -/
noncomputable def v36405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61372 group7_61372_valid 20 ⟨7, 61372, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36406. -/
noncomputable def v36406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61372 group7_61372_valid 21 ⟨7, 61372, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36407. -/
noncomputable def v36407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61372 group7_61372_valid 22 ⟨7, 61372, 4, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36408. -/
noncomputable def v36408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61372 group7_61372_valid 23 ⟨7, 61372, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36409. -/
noncomputable def v36409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61372 group7_61372_valid 24 ⟨7, 61372, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36410. -/
noncomputable def v36410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61372 group7_61372_valid 25 ⟨7, 61372, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36411. -/
noncomputable def v36411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61372 group7_61372_valid 26 ⟨7, 61372, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36412. -/
noncomputable def v36412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61372 group7_61372_valid 27 ⟨7, 61372, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36413. -/
noncomputable def v36413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61372 group7_61372_valid 28 ⟨7, 61372, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36414. -/
noncomputable def v36414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61372 group7_61372_valid 29 ⟨7, 61372, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36415. -/
noncomputable def v36415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61372 group7_61372_valid 30 ⟨7, 61372, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 61373. -/
noncomputable def group7Mask61373 : List PatternKey := [⟨7, 61373, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61373, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61373, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373,
    0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 2, 2,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 2, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61373, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 61373, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 61373, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61373, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373,
    3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 3, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 3, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 61373, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 4, 10, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 61373, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61373, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61373, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61373, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61373, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61373, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_61373_valid : ∀ k ∈ group7Mask61373, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (61373 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 36416. -/
noncomputable def v36416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 0 ⟨7, 61373, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36417. -/
noncomputable def v36417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 1 ⟨7, 61373, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36418. -/
noncomputable def v36418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 2 ⟨7, 61373, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36419. -/
noncomputable def v36419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 3 ⟨7, 61373, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36420. -/
noncomputable def v36420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 4 ⟨7, 61373, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36421. -/
noncomputable def v36421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 5 ⟨7, 61373, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36422. -/
noncomputable def v36422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 6 ⟨7, 61373, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36423. -/
noncomputable def v36423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 7 ⟨7, 61373, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36424. -/
noncomputable def v36424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 8 ⟨7, 61373, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36425. -/
noncomputable def v36425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 9 ⟨7, 61373, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36426. -/
noncomputable def v36426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 10 ⟨7, 61373, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36427. -/
noncomputable def v36427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 11 ⟨7, 61373, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36428. -/
noncomputable def v36428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 12 ⟨7, 61373, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36429. -/
noncomputable def v36429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 13 ⟨7, 61373, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36430. -/
noncomputable def v36430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 14 ⟨7, 61373, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36431. -/
noncomputable def v36431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 15 ⟨7, 61373, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36432. -/
noncomputable def v36432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 16 ⟨7, 61373, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36433. -/
noncomputable def v36433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 17 ⟨7, 61373, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36434. -/
noncomputable def v36434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 18 ⟨7, 61373, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36435. -/
noncomputable def v36435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 19 ⟨7, 61373, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36436. -/
noncomputable def v36436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 20 ⟨7, 61373, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36437. -/
noncomputable def v36437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 21 ⟨7, 61373, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36438. -/
noncomputable def v36438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 22 ⟨7, 61373, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36439. -/
noncomputable def v36439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 23 ⟨7, 61373, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36440. -/
noncomputable def v36440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 24 ⟨7, 61373, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36441. -/
noncomputable def v36441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 25 ⟨7, 61373, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36442. -/
noncomputable def v36442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 26 ⟨7, 61373, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36443. -/
noncomputable def v36443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 27 ⟨7, 61373, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36444. -/
noncomputable def v36444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 28 ⟨7, 61373, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36445. -/
noncomputable def v36445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 29 ⟨7, 61373, 4, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36446. -/
noncomputable def v36446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 30 ⟨7, 61373, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36447. -/
noncomputable def v36447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 31 ⟨7, 61373, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36448. -/
noncomputable def v36448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 32 ⟨7, 61373, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36449. -/
noncomputable def v36449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 33 ⟨7, 61373, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36450. -/
noncomputable def v36450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 34 ⟨7, 61373, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36451. -/
noncomputable def v36451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 35 ⟨7, 61373, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36452. -/
noncomputable def v36452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 36 ⟨7, 61373, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 36453. -/
noncomputable def v36453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61373 group7_61373_valid 37 ⟨7, 61373, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
end EN.Certificate.SharedKeys
