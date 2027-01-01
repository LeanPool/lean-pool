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
/-- The canonical keys on 7 active vertices and adjacency mask 112127. -/
noncomputable def group7Mask112127 : List PatternKey := [⟨7, 112127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 112127, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112127, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112127, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112127, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112127, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112127, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112127, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112127, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112127, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112127, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112127, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112127, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112127, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112127, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112127, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112127, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112127, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112127, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112127, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112127, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112127, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112127, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112127, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112127, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112127, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112127, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112127, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112127, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112127, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112127, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112127, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112127, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_112127_valid : ∀ k ∈ group7Mask112127, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (112127 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 37751. -/
noncomputable def v37751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 0 ⟨7, 112127, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37752. -/
noncomputable def v37752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 1 ⟨7, 112127, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37753. -/
noncomputable def v37753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 2 ⟨7, 112127, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37754. -/
noncomputable def v37754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 3 ⟨7, 112127, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37755. -/
noncomputable def v37755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 4 ⟨7, 112127, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37756. -/
noncomputable def v37756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 5 ⟨7, 112127, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37757. -/
noncomputable def v37757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 6 ⟨7, 112127, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37758. -/
noncomputable def v37758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 7 ⟨7, 112127, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37759. -/
noncomputable def v37759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 8 ⟨7, 112127, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37760. -/
noncomputable def v37760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 9 ⟨7, 112127, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37761. -/
noncomputable def v37761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 10 ⟨7, 112127, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37762. -/
noncomputable def v37762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 11 ⟨7, 112127, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37763. -/
noncomputable def v37763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 12 ⟨7, 112127, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37764. -/
noncomputable def v37764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 13 ⟨7, 112127, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37765. -/
noncomputable def v37765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 14 ⟨7, 112127, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37766. -/
noncomputable def v37766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 15 ⟨7, 112127, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37767. -/
noncomputable def v37767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 16 ⟨7, 112127, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37768. -/
noncomputable def v37768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 17 ⟨7, 112127, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37769. -/
noncomputable def v37769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 18 ⟨7, 112127, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37770. -/
noncomputable def v37770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 19 ⟨7, 112127, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37771. -/
noncomputable def v37771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 20 ⟨7, 112127, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37772. -/
noncomputable def v37772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 21 ⟨7, 112127, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37773. -/
noncomputable def v37773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 22 ⟨7, 112127, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37774. -/
noncomputable def v37774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 23 ⟨7, 112127, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37775. -/
noncomputable def v37775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 24 ⟨7, 112127, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37776. -/
noncomputable def v37776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 25 ⟨7, 112127, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37777. -/
noncomputable def v37777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 26 ⟨7, 112127, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37778. -/
noncomputable def v37778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 27 ⟨7, 112127, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37779. -/
noncomputable def v37779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 28 ⟨7, 112127, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37780. -/
noncomputable def v37780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 29 ⟨7, 112127, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37781. -/
noncomputable def v37781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 30 ⟨7, 112127, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37782. -/
noncomputable def v37782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 31 ⟨7, 112127, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37783. -/
noncomputable def v37783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 32 ⟨7, 112127, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37784. -/
noncomputable def v37784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 33 ⟨7, 112127, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37785. -/
noncomputable def v37785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 34 ⟨7, 112127, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37786. -/
noncomputable def v37786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 35 ⟨7, 112127, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37787. -/
noncomputable def v37787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 36 ⟨7, 112127, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37788. -/
noncomputable def v37788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 37 ⟨7, 112127, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37789. -/
noncomputable def v37789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 38 ⟨7, 112127, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37790. -/
noncomputable def v37790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 39 ⟨7, 112127, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37791. -/
noncomputable def v37791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 40 ⟨7, 112127, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37792. -/
noncomputable def v37792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 41 ⟨7, 112127, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37793. -/
noncomputable def v37793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 42 ⟨7, 112127, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37794. -/
noncomputable def v37794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 43 ⟨7, 112127, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37795. -/
noncomputable def v37795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 44 ⟨7, 112127, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37796. -/
noncomputable def v37796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 45 ⟨7, 112127, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37797. -/
noncomputable def v37797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 46 ⟨7, 112127, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37798. -/
noncomputable def v37798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 47 ⟨7, 112127, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37799. -/
noncomputable def v37799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 48 ⟨7, 112127, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37800. -/
noncomputable def v37800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 49 ⟨7, 112127, 6, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37801. -/
noncomputable def v37801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 50 ⟨7, 112127, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37802. -/
noncomputable def v37802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 51 ⟨7, 112127, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37803. -/
noncomputable def v37803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 52 ⟨7, 112127, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37804. -/
noncomputable def v37804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 53 ⟨7, 112127, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37805. -/
noncomputable def v37805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 54 ⟨7, 112127, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37806. -/
noncomputable def v37806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 55 ⟨7, 112127, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37807. -/
noncomputable def v37807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 56 ⟨7, 112127, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37808. -/
noncomputable def v37808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 57 ⟨7, 112127, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37809. -/
noncomputable def v37809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 58 ⟨7, 112127, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37810. -/
noncomputable def v37810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 59 ⟨7, 112127, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37811. -/
noncomputable def v37811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 60 ⟨7, 112127, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37812. -/
noncomputable def v37812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 61 ⟨7, 112127, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37813. -/
noncomputable def v37813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 62 ⟨7, 112127, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37814. -/
noncomputable def v37814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 63 ⟨7, 112127, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37815. -/
noncomputable def v37815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112127 group7_112127_valid 64 ⟨7, 112127, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 112638. -/
noncomputable def group7Mask112638 : List PatternKey := [⟨7, 112638, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 112638, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112638, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112638, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112638, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112638, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112638, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112638, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112638, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112638, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112638, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112638, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112638, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112638, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112638, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112638, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_112638_valid : ∀ k ∈ group7Mask112638, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (112638 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 37816. -/
noncomputable def v37816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112638 group7_112638_valid 0 ⟨7, 112638, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37817. -/
noncomputable def v37817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112638 group7_112638_valid 1 ⟨7, 112638, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37818. -/
noncomputable def v37818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112638 group7_112638_valid 2 ⟨7, 112638, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37819. -/
noncomputable def v37819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112638 group7_112638_valid 3 ⟨7, 112638, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37820. -/
noncomputable def v37820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112638 group7_112638_valid 4 ⟨7, 112638, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37821. -/
noncomputable def v37821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112638 group7_112638_valid 5 ⟨7, 112638, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37822. -/
noncomputable def v37822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112638 group7_112638_valid 6 ⟨7, 112638, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37823. -/
noncomputable def v37823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112638 group7_112638_valid 7 ⟨7, 112638, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37824. -/
noncomputable def v37824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112638 group7_112638_valid 8 ⟨7, 112638, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37825. -/
noncomputable def v37825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112638 group7_112638_valid 9 ⟨7, 112638, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37826. -/
noncomputable def v37826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112638 group7_112638_valid 10 ⟨7, 112638, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37827. -/
noncomputable def v37827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112638 group7_112638_valid 11 ⟨7, 112638, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37828. -/
noncomputable def v37828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112638 group7_112638_valid 12 ⟨7, 112638, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37829. -/
noncomputable def v37829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112638 group7_112638_valid 13 ⟨7, 112638, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37830. -/
noncomputable def v37830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112638 group7_112638_valid 14 ⟨7, 112638, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37831. -/
noncomputable def v37831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112638 group7_112638_valid 15 ⟨7, 112638, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 112639. -/
noncomputable def group7Mask112639 : List PatternKey := [⟨7, 112639, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 112639, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112639, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112639, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112639, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112639, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112639, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112639, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112639, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112639, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112639, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112639, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112639, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112639, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112639, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112639, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112639, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112639, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112639, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112639, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_112639_valid : ∀ k ∈ group7Mask112639, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (112639 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 37832. -/
noncomputable def v37832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112639 group7_112639_valid 0 ⟨7, 112639, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37833. -/
noncomputable def v37833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112639 group7_112639_valid 1 ⟨7, 112639, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37834. -/
noncomputable def v37834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112639 group7_112639_valid 2 ⟨7, 112639, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37835. -/
noncomputable def v37835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112639 group7_112639_valid 3 ⟨7, 112639, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37836. -/
noncomputable def v37836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112639 group7_112639_valid 4 ⟨7, 112639, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37837. -/
noncomputable def v37837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112639 group7_112639_valid 5 ⟨7, 112639, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37838. -/
noncomputable def v37838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112639 group7_112639_valid 6 ⟨7, 112639, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37839. -/
noncomputable def v37839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112639 group7_112639_valid 7 ⟨7, 112639, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37840. -/
noncomputable def v37840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112639 group7_112639_valid 8 ⟨7, 112639, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37841. -/
noncomputable def v37841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112639 group7_112639_valid 9 ⟨7, 112639, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37842. -/
noncomputable def v37842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112639 group7_112639_valid 10 ⟨7, 112639, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37843. -/
noncomputable def v37843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112639 group7_112639_valid 11 ⟨7, 112639, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37844. -/
noncomputable def v37844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112639 group7_112639_valid 12 ⟨7, 112639, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37845. -/
noncomputable def v37845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112639 group7_112639_valid 13 ⟨7, 112639, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37846. -/
noncomputable def v37846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112639 group7_112639_valid 14 ⟨7, 112639, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37847. -/
noncomputable def v37847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112639 group7_112639_valid 15 ⟨7, 112639, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37848. -/
noncomputable def v37848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112639 group7_112639_valid 16 ⟨7, 112639, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37849. -/
noncomputable def v37849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112639 group7_112639_valid 17 ⟨7, 112639, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37850. -/
noncomputable def v37850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112639 group7_112639_valid 18 ⟨7, 112639, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37851. -/
noncomputable def v37851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112639 group7_112639_valid 19 ⟨7, 112639, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 113640. -/
noncomputable def group7Mask113640 : List PatternKey := [⟨7, 113640, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 113640, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113640, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113640, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113640, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113640, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113640, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113640, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113640, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113640, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113640, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113640, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113640, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113640, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113640, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113640, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113640, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113640, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113640, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113640, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113640, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_113640_valid : ∀ k ∈ group7Mask113640, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (113640 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 37852. -/
noncomputable def v37852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113640 group7_113640_valid 0 ⟨7, 113640, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37853. -/
noncomputable def v37853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113640 group7_113640_valid 1 ⟨7, 113640, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37854. -/
noncomputable def v37854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113640 group7_113640_valid 2 ⟨7, 113640, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37855. -/
noncomputable def v37855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113640 group7_113640_valid 3 ⟨7, 113640, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37856. -/
noncomputable def v37856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113640 group7_113640_valid 4 ⟨7, 113640, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37857. -/
noncomputable def v37857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113640 group7_113640_valid 5 ⟨7, 113640, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37858. -/
noncomputable def v37858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113640 group7_113640_valid 6 ⟨7, 113640, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37859. -/
noncomputable def v37859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113640 group7_113640_valid 7 ⟨7, 113640, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37860. -/
noncomputable def v37860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113640 group7_113640_valid 8 ⟨7, 113640, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37861. -/
noncomputable def v37861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113640 group7_113640_valid 9 ⟨7, 113640, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37862. -/
noncomputable def v37862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113640 group7_113640_valid 10 ⟨7, 113640, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37863. -/
noncomputable def v37863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113640 group7_113640_valid 11 ⟨7, 113640, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37864. -/
noncomputable def v37864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113640 group7_113640_valid 12 ⟨7, 113640, 6, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37865. -/
noncomputable def v37865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113640 group7_113640_valid 13 ⟨7, 113640, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37866. -/
noncomputable def v37866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113640 group7_113640_valid 14 ⟨7, 113640, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37867. -/
noncomputable def v37867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113640 group7_113640_valid 15 ⟨7, 113640, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37868. -/
noncomputable def v37868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113640 group7_113640_valid 16 ⟨7, 113640, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37869. -/
noncomputable def v37869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113640 group7_113640_valid 17 ⟨7, 113640, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37870. -/
noncomputable def v37870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113640 group7_113640_valid 18 ⟨7, 113640, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37871. -/
noncomputable def v37871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113640 group7_113640_valid 19 ⟨7, 113640, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37872. -/
noncomputable def v37872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113640 group7_113640_valid 20 ⟨7, 113640, 9, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 113641. -/
noncomputable def group7Mask113641 : List PatternKey := [⟨7, 113641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 113641, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113641, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113641, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113641, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113641, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113641, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113641, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113641, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113641, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113641, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113641, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113641, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113641, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113641, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113641, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113641, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113641, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113641, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113641, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113641, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113641, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113641, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113641, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113641, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113641, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_113641_valid : ∀ k ∈ group7Mask113641, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (113641 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 37873. -/
noncomputable def v37873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 0 ⟨7, 113641, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37874. -/
noncomputable def v37874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 1 ⟨7, 113641, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37875. -/
noncomputable def v37875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 2 ⟨7, 113641, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37876. -/
noncomputable def v37876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 3 ⟨7, 113641, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37877. -/
noncomputable def v37877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 4 ⟨7, 113641, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37878. -/
noncomputable def v37878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 5 ⟨7, 113641, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37879. -/
noncomputable def v37879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 6 ⟨7, 113641, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37880. -/
noncomputable def v37880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 7 ⟨7, 113641, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37881. -/
noncomputable def v37881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 8 ⟨7, 113641, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37882. -/
noncomputable def v37882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 9 ⟨7, 113641, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37883. -/
noncomputable def v37883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 10 ⟨7, 113641, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37884. -/
noncomputable def v37884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 11 ⟨7, 113641, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37885. -/
noncomputable def v37885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 12 ⟨7, 113641, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37886. -/
noncomputable def v37886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 13 ⟨7, 113641, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37887. -/
noncomputable def v37887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 14 ⟨7, 113641, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37888. -/
noncomputable def v37888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 15 ⟨7, 113641, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37889. -/
noncomputable def v37889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 16 ⟨7, 113641, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37890. -/
noncomputable def v37890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 17 ⟨7, 113641, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37891. -/
noncomputable def v37891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 18 ⟨7, 113641, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37892. -/
noncomputable def v37892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 19 ⟨7, 113641, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37893. -/
noncomputable def v37893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 20 ⟨7, 113641, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37894. -/
noncomputable def v37894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 21 ⟨7, 113641, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37895. -/
noncomputable def v37895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 22 ⟨7, 113641, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37896. -/
noncomputable def v37896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 23 ⟨7, 113641, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37897. -/
noncomputable def v37897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 24 ⟨7, 113641, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37898. -/
noncomputable def v37898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 25 ⟨7, 113641, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37899. -/
noncomputable def v37899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 26 ⟨7, 113641, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37900. -/
noncomputable def v37900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 27 ⟨7, 113641, 6, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37901. -/
noncomputable def v37901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 28 ⟨7, 113641, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37902. -/
noncomputable def v37902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 29 ⟨7, 113641, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37903. -/
noncomputable def v37903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 30 ⟨7, 113641, 6, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37904. -/
noncomputable def v37904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 31 ⟨7, 113641, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37905. -/
noncomputable def v37905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 32 ⟨7, 113641, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37906. -/
noncomputable def v37906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 33 ⟨7, 113641, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37907. -/
noncomputable def v37907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 34 ⟨7, 113641, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37908. -/
noncomputable def v37908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 35 ⟨7, 113641, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37909. -/
noncomputable def v37909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 36 ⟨7, 113641, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37910. -/
noncomputable def v37910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 37 ⟨7, 113641, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37911. -/
noncomputable def v37911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 38 ⟨7, 113641, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37912. -/
noncomputable def v37912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 39 ⟨7, 113641, 9, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37913. -/
noncomputable def v37913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 40 ⟨7, 113641, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37914. -/
noncomputable def v37914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 41 ⟨7, 113641, 9, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37915. -/
noncomputable def v37915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 42 ⟨7, 113641, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37916. -/
noncomputable def v37916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 43 ⟨7, 113641, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37917. -/
noncomputable def v37917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 44 ⟨7, 113641, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37918. -/
noncomputable def v37918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 45 ⟨7, 113641, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37919. -/
noncomputable def v37919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 46 ⟨7, 113641, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37920. -/
noncomputable def v37920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 47 ⟨7, 113641, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37921. -/
noncomputable def v37921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 48 ⟨7, 113641, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37922. -/
noncomputable def v37922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 49 ⟨7, 113641, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37923. -/
noncomputable def v37923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113641 group7_113641_valid 50 ⟨7, 113641, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 113643. -/
noncomputable def group7Mask113643 : List PatternKey := [⟨7, 113643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 113643, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113643, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113643, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113643, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113643, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113643, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113643, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113643, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113643, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113643, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113643, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113643, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113643, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113643, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113643, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113643, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113643, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113643, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113643, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113643, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113643, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113643, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113643, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113643, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113643, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113643, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113643, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_113643_valid : ∀ k ∈ group7Mask113643, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (113643 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 37924. -/
noncomputable def v37924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 0 ⟨7, 113643, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37925. -/
noncomputable def v37925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 1 ⟨7, 113643, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37926. -/
noncomputable def v37926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 2 ⟨7, 113643, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37927. -/
noncomputable def v37927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 3 ⟨7, 113643, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37928. -/
noncomputable def v37928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 4 ⟨7, 113643, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37929. -/
noncomputable def v37929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 5 ⟨7, 113643, 0, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37930. -/
noncomputable def v37930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 6 ⟨7, 113643, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37931. -/
noncomputable def v37931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 7 ⟨7, 113643, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37932. -/
noncomputable def v37932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 8 ⟨7, 113643, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37933. -/
noncomputable def v37933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 9 ⟨7, 113643, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37934. -/
noncomputable def v37934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 10 ⟨7, 113643, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37935. -/
noncomputable def v37935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 11 ⟨7, 113643, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37936. -/
noncomputable def v37936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 12 ⟨7, 113643, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37937. -/
noncomputable def v37937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 13 ⟨7, 113643, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37938. -/
noncomputable def v37938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 14 ⟨7, 113643, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37939. -/
noncomputable def v37939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 15 ⟨7, 113643, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37940. -/
noncomputable def v37940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 16 ⟨7, 113643, 3, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37941. -/
noncomputable def v37941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 17 ⟨7, 113643, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37942. -/
noncomputable def v37942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 18 ⟨7, 113643, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37943. -/
noncomputable def v37943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 19 ⟨7, 113643, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37944. -/
noncomputable def v37944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 20 ⟨7, 113643, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37945. -/
noncomputable def v37945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 21 ⟨7, 113643, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37946. -/
noncomputable def v37946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 22 ⟨7, 113643, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37947. -/
noncomputable def v37947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 23 ⟨7, 113643, 5, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37948. -/
noncomputable def v37948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 24 ⟨7, 113643, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37949. -/
noncomputable def v37949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 25 ⟨7, 113643, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37950. -/
noncomputable def v37950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 26 ⟨7, 113643, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37951. -/
noncomputable def v37951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 27 ⟨7, 113643, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37952. -/
noncomputable def v37952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 28 ⟨7, 113643, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37953. -/
noncomputable def v37953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 29 ⟨7, 113643, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37954. -/
noncomputable def v37954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 30 ⟨7, 113643, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37955. -/
noncomputable def v37955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 31 ⟨7, 113643, 6, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37956. -/
noncomputable def v37956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 32 ⟨7, 113643, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37957. -/
noncomputable def v37957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 33 ⟨7, 113643, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37958. -/
noncomputable def v37958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 34 ⟨7, 113643, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37959. -/
noncomputable def v37959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 35 ⟨7, 113643, 7, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37960. -/
noncomputable def v37960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 36 ⟨7, 113643, 7, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37961. -/
noncomputable def v37961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 37 ⟨7, 113643, 7, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37962. -/
noncomputable def v37962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 38 ⟨7, 113643, 7, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37963. -/
noncomputable def v37963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 39 ⟨7, 113643, 7, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37964. -/
noncomputable def v37964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 40 ⟨7, 113643, 7, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37965. -/
noncomputable def v37965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 41 ⟨7, 113643, 7, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37966. -/
noncomputable def v37966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 42 ⟨7, 113643, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37967. -/
noncomputable def v37967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 43 ⟨7, 113643, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37968. -/
noncomputable def v37968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 44 ⟨7, 113643, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37969. -/
noncomputable def v37969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 45 ⟨7, 113643, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37970. -/
noncomputable def v37970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 46 ⟨7, 113643, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37971. -/
noncomputable def v37971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 47 ⟨7, 113643, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37972. -/
noncomputable def v37972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 48 ⟨7, 113643, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37973. -/
noncomputable def v37973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 49 ⟨7, 113643, 9, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37974. -/
noncomputable def v37974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 50 ⟨7, 113643, 9, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37975. -/
noncomputable def v37975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 51 ⟨7, 113643, 9, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37976. -/
noncomputable def v37976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 52 ⟨7, 113643, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37977. -/
noncomputable def v37977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 53 ⟨7, 113643, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37978. -/
noncomputable def v37978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113643 group7_113643_valid 54 ⟨7, 113643, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 113647. -/
noncomputable def group7Mask113647 : List PatternKey := [⟨7, 113647, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 113647, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113647, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113647, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113647, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113647, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113647, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113647, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113647, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113647, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113647, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113647, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113647, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113647, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113647, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113647, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113647, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113647, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113647, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113647, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113647, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113647, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113647, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113647, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113647, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113647, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113647, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113647, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113647, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113647, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113647, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_113647_valid : ∀ k ∈ group7Mask113647, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (113647 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 37979. -/
noncomputable def v37979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113647 group7_113647_valid 0 ⟨7, 113647, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37980. -/
noncomputable def v37980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113647 group7_113647_valid 1 ⟨7, 113647, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37981. -/
noncomputable def v37981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113647 group7_113647_valid 2 ⟨7, 113647, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37982. -/
noncomputable def v37982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113647 group7_113647_valid 3 ⟨7, 113647, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37983. -/
noncomputable def v37983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113647 group7_113647_valid 4 ⟨7, 113647, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37984. -/
noncomputable def v37984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113647 group7_113647_valid 5 ⟨7, 113647, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37985. -/
noncomputable def v37985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113647 group7_113647_valid 6 ⟨7, 113647, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37986. -/
noncomputable def v37986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113647 group7_113647_valid 7 ⟨7, 113647, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37987. -/
noncomputable def v37987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113647 group7_113647_valid 8 ⟨7, 113647, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37988. -/
noncomputable def v37988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113647 group7_113647_valid 9 ⟨7, 113647, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37989. -/
noncomputable def v37989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113647 group7_113647_valid 10 ⟨7, 113647, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37990. -/
noncomputable def v37990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113647 group7_113647_valid 11 ⟨7, 113647, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37991. -/
noncomputable def v37991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113647 group7_113647_valid 12 ⟨7, 113647, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37992. -/
noncomputable def v37992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113647 group7_113647_valid 13 ⟨7, 113647, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37993. -/
noncomputable def v37993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113647 group7_113647_valid 14 ⟨7, 113647, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37994. -/
noncomputable def v37994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113647 group7_113647_valid 15 ⟨7, 113647, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37995. -/
noncomputable def v37995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113647 group7_113647_valid 16 ⟨7, 113647, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37996. -/
noncomputable def v37996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113647 group7_113647_valid 17 ⟨7, 113647, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37997. -/
noncomputable def v37997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113647 group7_113647_valid 18 ⟨7, 113647, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37998. -/
noncomputable def v37998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113647 group7_113647_valid 19 ⟨7, 113647, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37999. -/
noncomputable def v37999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113647 group7_113647_valid 20 ⟨7, 113647, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38000. -/
noncomputable def v38000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113647 group7_113647_valid 21 ⟨7, 113647, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38001. -/
noncomputable def v38001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113647 group7_113647_valid 22 ⟨7, 113647, 6, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38002. -/
noncomputable def v38002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113647 group7_113647_valid 23 ⟨7, 113647, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38003. -/
noncomputable def v38003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113647 group7_113647_valid 24 ⟨7, 113647, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38004. -/
noncomputable def v38004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113647 group7_113647_valid 25 ⟨7, 113647, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38005. -/
noncomputable def v38005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113647 group7_113647_valid 26 ⟨7, 113647, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38006. -/
noncomputable def v38006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113647 group7_113647_valid 27 ⟨7, 113647, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38007. -/
noncomputable def v38007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113647 group7_113647_valid 28 ⟨7, 113647, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38008. -/
noncomputable def v38008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113647 group7_113647_valid 29 ⟨7, 113647, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38009. -/
noncomputable def v38009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113647 group7_113647_valid 30 ⟨7, 113647, 9, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 113656. -/
noncomputable def group7Mask113656 : List PatternKey := [⟨7, 113656, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 113656, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113656, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113656, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113656, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113656, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113656, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113656, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113656, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113656, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113656, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113656, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113656, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113656, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113656, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113656, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113656, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_113656_valid : ∀ k ∈ group7Mask113656, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (113656 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 38010. -/
noncomputable def v38010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113656 group7_113656_valid 0 ⟨7, 113656, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38011. -/
noncomputable def v38011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113656 group7_113656_valid 1 ⟨7, 113656, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38012. -/
noncomputable def v38012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113656 group7_113656_valid 2 ⟨7, 113656, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38013. -/
noncomputable def v38013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113656 group7_113656_valid 3 ⟨7, 113656, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38014. -/
noncomputable def v38014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113656 group7_113656_valid 4 ⟨7, 113656, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38015. -/
noncomputable def v38015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113656 group7_113656_valid 5 ⟨7, 113656, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38016. -/
noncomputable def v38016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113656 group7_113656_valid 6 ⟨7, 113656, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38017. -/
noncomputable def v38017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113656 group7_113656_valid 7 ⟨7, 113656, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38018. -/
noncomputable def v38018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113656 group7_113656_valid 8 ⟨7, 113656, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38019. -/
noncomputable def v38019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113656 group7_113656_valid 9 ⟨7, 113656, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38020. -/
noncomputable def v38020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113656 group7_113656_valid 10 ⟨7, 113656, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38021. -/
noncomputable def v38021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113656 group7_113656_valid 11 ⟨7, 113656, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38022. -/
noncomputable def v38022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113656 group7_113656_valid 12 ⟨7, 113656, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38023. -/
noncomputable def v38023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113656 group7_113656_valid 13 ⟨7, 113656, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38024. -/
noncomputable def v38024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113656 group7_113656_valid 14 ⟨7, 113656, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38025. -/
noncomputable def v38025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113656 group7_113656_valid 15 ⟨7, 113656, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38026. -/
noncomputable def v38026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113656 group7_113656_valid 16 ⟨7, 113656, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 113657. -/
noncomputable def group7Mask113657 : List PatternKey := [⟨7, 113657, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 113657, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113657, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113657, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113657, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113657, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113657, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113657, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113657, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113657, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113657, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113657, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113657, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113657, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113657, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113657, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113657, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113657, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113657, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113657, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113657, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113657, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113657, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113657, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113657, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113657, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113657, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113657, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113657, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113657, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113657, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113657, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113657, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113657, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113657, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113657, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113657, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113657, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_113657_valid : ∀ k ∈ group7Mask113657, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (113657 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 38027. -/
noncomputable def v38027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 0 ⟨7, 113657, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38028. -/
noncomputable def v38028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 1 ⟨7, 113657, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38029. -/
noncomputable def v38029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 2 ⟨7, 113657, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38030. -/
noncomputable def v38030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 3 ⟨7, 113657, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38031. -/
noncomputable def v38031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 4 ⟨7, 113657, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38032. -/
noncomputable def v38032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 5 ⟨7, 113657, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38033. -/
noncomputable def v38033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 6 ⟨7, 113657, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38034. -/
noncomputable def v38034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 7 ⟨7, 113657, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38035. -/
noncomputable def v38035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 8 ⟨7, 113657, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38036. -/
noncomputable def v38036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 9 ⟨7, 113657, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38037. -/
noncomputable def v38037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 10 ⟨7, 113657, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38038. -/
noncomputable def v38038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 11 ⟨7, 113657, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38039. -/
noncomputable def v38039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 12 ⟨7, 113657, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38040. -/
noncomputable def v38040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 13 ⟨7, 113657, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38041. -/
noncomputable def v38041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 14 ⟨7, 113657, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38042. -/
noncomputable def v38042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 15 ⟨7, 113657, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38043. -/
noncomputable def v38043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 16 ⟨7, 113657, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38044. -/
noncomputable def v38044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 17 ⟨7, 113657, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38045. -/
noncomputable def v38045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 18 ⟨7, 113657, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38046. -/
noncomputable def v38046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 19 ⟨7, 113657, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38047. -/
noncomputable def v38047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 20 ⟨7, 113657, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38048. -/
noncomputable def v38048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 21 ⟨7, 113657, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38049. -/
noncomputable def v38049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 22 ⟨7, 113657, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38050. -/
noncomputable def v38050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 23 ⟨7, 113657, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38051. -/
noncomputable def v38051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 24 ⟨7, 113657, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38052. -/
noncomputable def v38052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 25 ⟨7, 113657, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38053. -/
noncomputable def v38053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 26 ⟨7, 113657, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38054. -/
noncomputable def v38054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 27 ⟨7, 113657, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38055. -/
noncomputable def v38055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 28 ⟨7, 113657, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38056. -/
noncomputable def v38056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 29 ⟨7, 113657, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38057. -/
noncomputable def v38057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 30 ⟨7, 113657, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38058. -/
noncomputable def v38058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 31 ⟨7, 113657, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38059. -/
noncomputable def v38059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 32 ⟨7, 113657, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38060. -/
noncomputable def v38060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 33 ⟨7, 113657, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38061. -/
noncomputable def v38061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 34 ⟨7, 113657, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38062. -/
noncomputable def v38062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 35 ⟨7, 113657, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38063. -/
noncomputable def v38063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 36 ⟨7, 113657, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38064. -/
noncomputable def v38064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113657 group7_113657_valid 37 ⟨7, 113657, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 113659. -/
noncomputable def group7Mask113659 : List PatternKey := [⟨7, 113659, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 113659, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113659, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113659, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113659, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113659, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113659, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113659, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113659, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113659, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113659, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113659, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113659, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113659, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113659, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113659, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113659, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113659, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113659, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113659, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_113659_valid : ∀ k ∈ group7Mask113659, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (113659 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 38065. -/
noncomputable def v38065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 0 ⟨7, 113659, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38066. -/
noncomputable def v38066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 1 ⟨7, 113659, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38067. -/
noncomputable def v38067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 2 ⟨7, 113659, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38068. -/
noncomputable def v38068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 3 ⟨7, 113659, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38069. -/
noncomputable def v38069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 4 ⟨7, 113659, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38070. -/
noncomputable def v38070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 5 ⟨7, 113659, 0, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38071. -/
noncomputable def v38071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 6 ⟨7, 113659, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38072. -/
noncomputable def v38072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 7 ⟨7, 113659, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38073. -/
noncomputable def v38073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 8 ⟨7, 113659, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38074. -/
noncomputable def v38074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 9 ⟨7, 113659, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38075. -/
noncomputable def v38075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 10 ⟨7, 113659, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38076. -/
noncomputable def v38076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 11 ⟨7, 113659, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38077. -/
noncomputable def v38077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 12 ⟨7, 113659, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38078. -/
noncomputable def v38078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 13 ⟨7, 113659, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38079. -/
noncomputable def v38079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 14 ⟨7, 113659, 3, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38080. -/
noncomputable def v38080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 15 ⟨7, 113659, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38081. -/
noncomputable def v38081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 16 ⟨7, 113659, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38082. -/
noncomputable def v38082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 17 ⟨7, 113659, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38083. -/
noncomputable def v38083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 18 ⟨7, 113659, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38084. -/
noncomputable def v38084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 19 ⟨7, 113659, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38085. -/
noncomputable def v38085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 20 ⟨7, 113659, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38086. -/
noncomputable def v38086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 21 ⟨7, 113659, 5, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38087. -/
noncomputable def v38087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 22 ⟨7, 113659, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38088. -/
noncomputable def v38088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 23 ⟨7, 113659, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38089. -/
noncomputable def v38089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 24 ⟨7, 113659, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38090. -/
noncomputable def v38090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 25 ⟨7, 113659, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38091. -/
noncomputable def v38091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 26 ⟨7, 113659, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38092. -/
noncomputable def v38092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 27 ⟨7, 113659, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38093. -/
noncomputable def v38093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 28 ⟨7, 113659, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38094. -/
noncomputable def v38094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 29 ⟨7, 113659, 7, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38095. -/
noncomputable def v38095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 30 ⟨7, 113659, 7, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38096. -/
noncomputable def v38096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 31 ⟨7, 113659, 7, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38097. -/
noncomputable def v38097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 32 ⟨7, 113659, 7, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38098. -/
noncomputable def v38098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 33 ⟨7, 113659, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38099. -/
noncomputable def v38099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 34 ⟨7, 113659, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38100. -/
noncomputable def v38100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 35 ⟨7, 113659, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38101. -/
noncomputable def v38101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 36 ⟨7, 113659, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38102. -/
noncomputable def v38102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 37 ⟨7, 113659, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38103. -/
noncomputable def v38103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 38 ⟨7, 113659, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38104. -/
noncomputable def v38104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 39 ⟨7, 113659, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38105. -/
noncomputable def v38105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113659 group7_113659_valid 40 ⟨7, 113659, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 113663. -/
noncomputable def group7Mask113663 : List PatternKey := [⟨7, 113663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 113663, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113663, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113663, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113663, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113663, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113663, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113663, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113663, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113663, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113663, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113663, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113663, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113663, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113663, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113663, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113663, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113663, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113663, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113663, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113663, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113663, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113663, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113663, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113663, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_113663_valid : ∀ k ∈ group7Mask113663, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (113663 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 38106. -/
noncomputable def v38106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113663 group7_113663_valid 0 ⟨7, 113663, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38107. -/
noncomputable def v38107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113663 group7_113663_valid 1 ⟨7, 113663, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38108. -/
noncomputable def v38108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113663 group7_113663_valid 2 ⟨7, 113663, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38109. -/
noncomputable def v38109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113663 group7_113663_valid 3 ⟨7, 113663, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38110. -/
noncomputable def v38110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113663 group7_113663_valid 4 ⟨7, 113663, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38111. -/
noncomputable def v38111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113663 group7_113663_valid 5 ⟨7, 113663, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38112. -/
noncomputable def v38112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113663 group7_113663_valid 6 ⟨7, 113663, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38113. -/
noncomputable def v38113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113663 group7_113663_valid 7 ⟨7, 113663, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38114. -/
noncomputable def v38114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113663 group7_113663_valid 8 ⟨7, 113663, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38115. -/
noncomputable def v38115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113663 group7_113663_valid 9 ⟨7, 113663, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38116. -/
noncomputable def v38116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113663 group7_113663_valid 10 ⟨7, 113663, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38117. -/
noncomputable def v38117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113663 group7_113663_valid 11 ⟨7, 113663, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38118. -/
noncomputable def v38118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113663 group7_113663_valid 12 ⟨7, 113663, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38119. -/
noncomputable def v38119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113663 group7_113663_valid 13 ⟨7, 113663, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38120. -/
noncomputable def v38120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113663 group7_113663_valid 14 ⟨7, 113663, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38121. -/
noncomputable def v38121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113663 group7_113663_valid 15 ⟨7, 113663, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38122. -/
noncomputable def v38122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113663 group7_113663_valid 16 ⟨7, 113663, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38123. -/
noncomputable def v38123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113663 group7_113663_valid 17 ⟨7, 113663, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38124. -/
noncomputable def v38124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113663 group7_113663_valid 18 ⟨7, 113663, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38125. -/
noncomputable def v38125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113663 group7_113663_valid 19 ⟨7, 113663, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38126. -/
noncomputable def v38126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113663 group7_113663_valid 20 ⟨7, 113663, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38127. -/
noncomputable def v38127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113663 group7_113663_valid 21 ⟨7, 113663, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38128. -/
noncomputable def v38128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113663 group7_113663_valid 22 ⟨7, 113663, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38129. -/
noncomputable def v38129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113663 group7_113663_valid 23 ⟨7, 113663, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38130. -/
noncomputable def v38130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113663 group7_113663_valid 24 ⟨7, 113663, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 113961. -/
noncomputable def group7Mask113961 : List PatternKey := [⟨7, 113961, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 113961, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113961, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113961, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113961, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113961, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113961, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113961, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113961, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113961, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113961, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113961, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113961, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113961, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113961, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_113961_valid : ∀ k ∈ group7Mask113961, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (113961 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 38131. -/
noncomputable def v38131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113961 group7_113961_valid 0 ⟨7, 113961, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38132. -/
noncomputable def v38132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113961 group7_113961_valid 1 ⟨7, 113961, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38133. -/
noncomputable def v38133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113961 group7_113961_valid 2 ⟨7, 113961, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38134. -/
noncomputable def v38134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113961 group7_113961_valid 3 ⟨7, 113961, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38135. -/
noncomputable def v38135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113961 group7_113961_valid 4 ⟨7, 113961, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38136. -/
noncomputable def v38136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113961 group7_113961_valid 5 ⟨7, 113961, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38137. -/
noncomputable def v38137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113961 group7_113961_valid 6 ⟨7, 113961, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38138. -/
noncomputable def v38138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113961 group7_113961_valid 7 ⟨7, 113961, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38139. -/
noncomputable def v38139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113961 group7_113961_valid 8 ⟨7, 113961, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38140. -/
noncomputable def v38140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113961 group7_113961_valid 9 ⟨7, 113961, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38141. -/
noncomputable def v38141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113961 group7_113961_valid 10 ⟨7, 113961, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38142. -/
noncomputable def v38142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113961 group7_113961_valid 11 ⟨7, 113961, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38143. -/
noncomputable def v38143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113961 group7_113961_valid 12 ⟨7, 113961, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38144. -/
noncomputable def v38144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113961 group7_113961_valid 13 ⟨7, 113961, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38145. -/
noncomputable def v38145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113961 group7_113961_valid 14 ⟨7, 113961, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 113963. -/
noncomputable def group7Mask113963 : List PatternKey := [⟨7, 113963, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 113963, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113963, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113963, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113963, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113963, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113963, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113963, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113963, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113963, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113963, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113963, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113963, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113963, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113963, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113963, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113963, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113963, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113963, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_113963_valid : ∀ k ∈ group7Mask113963, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (113963 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 38146. -/
noncomputable def v38146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 0 ⟨7, 113963, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38147. -/
noncomputable def v38147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 1 ⟨7, 113963, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38148. -/
noncomputable def v38148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 2 ⟨7, 113963, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38149. -/
noncomputable def v38149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 3 ⟨7, 113963, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38150. -/
noncomputable def v38150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 4 ⟨7, 113963, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38151. -/
noncomputable def v38151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 5 ⟨7, 113963, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38152. -/
noncomputable def v38152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 6 ⟨7, 113963, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38153. -/
noncomputable def v38153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 7 ⟨7, 113963, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38154. -/
noncomputable def v38154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 8 ⟨7, 113963, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38155. -/
noncomputable def v38155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 9 ⟨7, 113963, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38156. -/
noncomputable def v38156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 10 ⟨7, 113963, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38157. -/
noncomputable def v38157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 11 ⟨7, 113963, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38158. -/
noncomputable def v38158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 12 ⟨7, 113963, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38159. -/
noncomputable def v38159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 13 ⟨7, 113963, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38160. -/
noncomputable def v38160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 14 ⟨7, 113963, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38161. -/
noncomputable def v38161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 15 ⟨7, 113963, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38162. -/
noncomputable def v38162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 16 ⟨7, 113963, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38163. -/
noncomputable def v38163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 17 ⟨7, 113963, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38164. -/
noncomputable def v38164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 18 ⟨7, 113963, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38165. -/
noncomputable def v38165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 19 ⟨7, 113963, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38166. -/
noncomputable def v38166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 20 ⟨7, 113963, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38167. -/
noncomputable def v38167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 21 ⟨7, 113963, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38168. -/
noncomputable def v38168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 22 ⟨7, 113963, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38169. -/
noncomputable def v38169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 23 ⟨7, 113963, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38170. -/
noncomputable def v38170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 24 ⟨7, 113963, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38171. -/
noncomputable def v38171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 25 ⟨7, 113963, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38172. -/
noncomputable def v38172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 26 ⟨7, 113963, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38173. -/
noncomputable def v38173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 27 ⟨7, 113963, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38174. -/
noncomputable def v38174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 28 ⟨7, 113963, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38175. -/
noncomputable def v38175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 29 ⟨7, 113963, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38176. -/
noncomputable def v38176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 30 ⟨7, 113963, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38177. -/
noncomputable def v38177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 31 ⟨7, 113963, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38178. -/
noncomputable def v38178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 32 ⟨7, 113963, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38179. -/
noncomputable def v38179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 33 ⟨7, 113963, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38180. -/
noncomputable def v38180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 34 ⟨7, 113963, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38181. -/
noncomputable def v38181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113963 group7_113963_valid 35 ⟨7, 113963, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 113967. -/
noncomputable def group7Mask113967 : List PatternKey := [⟨7, 113967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 113967, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113967, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113967, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113967, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113967, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113967, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113967, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113967, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113967, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113967, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113967, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113967, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113967, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113967, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113967, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113967, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113967, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113967, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113967, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113967, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113967, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113967, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_113967_valid : ∀ k ∈ group7Mask113967, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (113967 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 38182. -/
noncomputable def v38182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 0 ⟨7, 113967, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38183. -/
noncomputable def v38183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 1 ⟨7, 113967, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38184. -/
noncomputable def v38184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 2 ⟨7, 113967, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38185. -/
noncomputable def v38185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 3 ⟨7, 113967, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38186. -/
noncomputable def v38186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 4 ⟨7, 113967, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38187. -/
noncomputable def v38187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 5 ⟨7, 113967, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38188. -/
noncomputable def v38188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 6 ⟨7, 113967, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38189. -/
noncomputable def v38189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 7 ⟨7, 113967, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38190. -/
noncomputable def v38190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 8 ⟨7, 113967, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38191. -/
noncomputable def v38191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 9 ⟨7, 113967, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38192. -/
noncomputable def v38192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 10 ⟨7, 113967, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38193. -/
noncomputable def v38193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 11 ⟨7, 113967, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38194. -/
noncomputable def v38194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 12 ⟨7, 113967, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38195. -/
noncomputable def v38195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 13 ⟨7, 113967, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38196. -/
noncomputable def v38196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 14 ⟨7, 113967, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38197. -/
noncomputable def v38197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 15 ⟨7, 113967, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38198. -/
noncomputable def v38198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 16 ⟨7, 113967, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38199. -/
noncomputable def v38199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 17 ⟨7, 113967, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38200. -/
noncomputable def v38200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 18 ⟨7, 113967, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38201. -/
noncomputable def v38201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 19 ⟨7, 113967, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38202. -/
noncomputable def v38202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 20 ⟨7, 113967, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38203. -/
noncomputable def v38203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 21 ⟨7, 113967, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38204. -/
noncomputable def v38204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 22 ⟨7, 113967, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38205. -/
noncomputable def v38205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 23 ⟨7, 113967, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38206. -/
noncomputable def v38206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 24 ⟨7, 113967, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38207. -/
noncomputable def v38207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 25 ⟨7, 113967, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38208. -/
noncomputable def v38208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 26 ⟨7, 113967, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38209. -/
noncomputable def v38209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 27 ⟨7, 113967, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38210. -/
noncomputable def v38210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 28 ⟨7, 113967, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38211. -/
noncomputable def v38211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 29 ⟨7, 113967, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38212. -/
noncomputable def v38212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 30 ⟨7, 113967, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38213. -/
noncomputable def v38213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 31 ⟨7, 113967, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38214. -/
noncomputable def v38214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 32 ⟨7, 113967, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38215. -/
noncomputable def v38215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 33 ⟨7, 113967, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38216. -/
noncomputable def v38216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 34 ⟨7, 113967, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38217. -/
noncomputable def v38217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 35 ⟨7, 113967, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38218. -/
noncomputable def v38218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 36 ⟨7, 113967, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38219. -/
noncomputable def v38219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 37 ⟨7, 113967, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38220. -/
noncomputable def v38220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 38 ⟨7, 113967, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38221. -/
noncomputable def v38221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 39 ⟨7, 113967, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38222. -/
noncomputable def v38222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 40 ⟨7, 113967, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38223. -/
noncomputable def v38223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 41 ⟨7, 113967, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38224. -/
noncomputable def v38224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 42 ⟨7, 113967, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38225. -/
noncomputable def v38225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 43 ⟨7, 113967, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38226. -/
noncomputable def v38226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 44 ⟨7, 113967, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38227. -/
noncomputable def v38227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 45 ⟨7, 113967, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38228. -/
noncomputable def v38228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 46 ⟨7, 113967, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38229. -/
noncomputable def v38229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 47 ⟨7, 113967, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38230. -/
noncomputable def v38230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 48 ⟨7, 113967, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38231. -/
noncomputable def v38231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 49 ⟨7, 113967, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38232. -/
noncomputable def v38232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113967 group7_113967_valid 50 ⟨7, 113967, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 113969. -/
noncomputable def group7Mask113969 : List PatternKey := [⟨7, 113969, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 113969, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113969, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113969, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113969, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113969, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113969, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113969, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113969, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113969, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113969, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113969, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113969, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113969, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113969, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113969, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113969, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113969, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113969, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113969, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113969, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113969, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113969, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_113969_valid : ∀ k ∈ group7Mask113969, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (113969 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 38233. -/
noncomputable def v38233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113969 group7_113969_valid 0 ⟨7, 113969, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38234. -/
noncomputable def v38234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113969 group7_113969_valid 1 ⟨7, 113969, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38235. -/
noncomputable def v38235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113969 group7_113969_valid 2 ⟨7, 113969, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38236. -/
noncomputable def v38236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113969 group7_113969_valid 3 ⟨7, 113969, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38237. -/
noncomputable def v38237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113969 group7_113969_valid 4 ⟨7, 113969, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38238. -/
noncomputable def v38238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113969 group7_113969_valid 5 ⟨7, 113969, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38239. -/
noncomputable def v38239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113969 group7_113969_valid 6 ⟨7, 113969, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38240. -/
noncomputable def v38240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113969 group7_113969_valid 7 ⟨7, 113969, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38241. -/
noncomputable def v38241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113969 group7_113969_valid 8 ⟨7, 113969, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38242. -/
noncomputable def v38242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113969 group7_113969_valid 9 ⟨7, 113969, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38243. -/
noncomputable def v38243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113969 group7_113969_valid 10 ⟨7, 113969, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38244. -/
noncomputable def v38244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113969 group7_113969_valid 11 ⟨7, 113969, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38245. -/
noncomputable def v38245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113969 group7_113969_valid 12 ⟨7, 113969, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38246. -/
noncomputable def v38246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113969 group7_113969_valid 13 ⟨7, 113969, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38247. -/
noncomputable def v38247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113969 group7_113969_valid 14 ⟨7, 113969, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38248. -/
noncomputable def v38248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113969 group7_113969_valid 15 ⟨7, 113969, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38249. -/
noncomputable def v38249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113969 group7_113969_valid 16 ⟨7, 113969, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38250. -/
noncomputable def v38250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113969 group7_113969_valid 17 ⟨7, 113969, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38251. -/
noncomputable def v38251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113969 group7_113969_valid 18 ⟨7, 113969, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38252. -/
noncomputable def v38252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113969 group7_113969_valid 19 ⟨7, 113969, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38253. -/
noncomputable def v38253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113969 group7_113969_valid 20 ⟨7, 113969, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38254. -/
noncomputable def v38254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113969 group7_113969_valid 21 ⟨7, 113969, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38255. -/
noncomputable def v38255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113969 group7_113969_valid 22 ⟨7, 113969, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 113970. -/
noncomputable def group7Mask113970 : List PatternKey := [⟨7, 113970, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 113970, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113970, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113970, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113970, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113970, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113970, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113970, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113970, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113970, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113970, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113970, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113970, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113970, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113970, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113970, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_113970_valid : ∀ k ∈ group7Mask113970, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (113970 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 38256. -/
noncomputable def v38256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113970 group7_113970_valid 0 ⟨7, 113970, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38257. -/
noncomputable def v38257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113970 group7_113970_valid 1 ⟨7, 113970, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38258. -/
noncomputable def v38258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113970 group7_113970_valid 2 ⟨7, 113970, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38259. -/
noncomputable def v38259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113970 group7_113970_valid 3 ⟨7, 113970, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38260. -/
noncomputable def v38260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113970 group7_113970_valid 4 ⟨7, 113970, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38261. -/
noncomputable def v38261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113970 group7_113970_valid 5 ⟨7, 113970, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38262. -/
noncomputable def v38262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113970 group7_113970_valid 6 ⟨7, 113970, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38263. -/
noncomputable def v38263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113970 group7_113970_valid 7 ⟨7, 113970, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38264. -/
noncomputable def v38264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113970 group7_113970_valid 8 ⟨7, 113970, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38265. -/
noncomputable def v38265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113970 group7_113970_valid 9 ⟨7, 113970, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38266. -/
noncomputable def v38266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113970 group7_113970_valid 10 ⟨7, 113970, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38267. -/
noncomputable def v38267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113970 group7_113970_valid 11 ⟨7, 113970, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38268. -/
noncomputable def v38268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113970 group7_113970_valid 12 ⟨7, 113970, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38269. -/
noncomputable def v38269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113970 group7_113970_valid 13 ⟨7, 113970, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38270. -/
noncomputable def v38270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113970 group7_113970_valid 14 ⟨7, 113970, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38271. -/
noncomputable def v38271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113970 group7_113970_valid 15 ⟨7, 113970, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38272. -/
noncomputable def v38272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113970 group7_113970_valid 16 ⟨7, 113970, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38273. -/
noncomputable def v38273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113970 group7_113970_valid 17 ⟨7, 113970, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38274. -/
noncomputable def v38274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113970 group7_113970_valid 18 ⟨7, 113970, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38275. -/
noncomputable def v38275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113970 group7_113970_valid 19 ⟨7, 113970, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38276. -/
noncomputable def v38276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113970 group7_113970_valid 20 ⟨7, 113970, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38277. -/
noncomputable def v38277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113970 group7_113970_valid 21 ⟨7, 113970, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38278. -/
noncomputable def v38278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113970 group7_113970_valid 22 ⟨7, 113970, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38279. -/
noncomputable def v38279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113970 group7_113970_valid 23 ⟨7, 113970, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38280. -/
noncomputable def v38280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113970 group7_113970_valid 24 ⟨7, 113970, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38281. -/
noncomputable def v38281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113970 group7_113970_valid 25 ⟨7, 113970, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38282. -/
noncomputable def v38282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113970 group7_113970_valid 26 ⟨7, 113970, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38283. -/
noncomputable def v38283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113970 group7_113970_valid 27 ⟨7, 113970, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38284. -/
noncomputable def v38284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113970 group7_113970_valid 28 ⟨7, 113970, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38285. -/
noncomputable def v38285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113970 group7_113970_valid 29 ⟨7, 113970, 11, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38286. -/
noncomputable def v38286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113970 group7_113970_valid 30 ⟨7, 113970, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 113971. -/
noncomputable def group7Mask113971 : List PatternKey := [⟨7, 113971, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 113971, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113971, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_113971_valid : ∀ k ∈ group7Mask113971, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (113971 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 38287. -/
noncomputable def v38287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 0 ⟨7, 113971, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38288. -/
noncomputable def v38288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 1 ⟨7, 113971, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38289. -/
noncomputable def v38289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 2 ⟨7, 113971, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38290. -/
noncomputable def v38290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 3 ⟨7, 113971, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38291. -/
noncomputable def v38291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 4 ⟨7, 113971, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38292. -/
noncomputable def v38292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 5 ⟨7, 113971, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38293. -/
noncomputable def v38293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 6 ⟨7, 113971, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38294. -/
noncomputable def v38294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 7 ⟨7, 113971, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38295. -/
noncomputable def v38295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 8 ⟨7, 113971, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38296. -/
noncomputable def v38296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 9 ⟨7, 113971, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38297. -/
noncomputable def v38297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 10 ⟨7, 113971, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38298. -/
noncomputable def v38298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 11 ⟨7, 113971, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38299. -/
noncomputable def v38299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 12 ⟨7, 113971, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38300. -/
noncomputable def v38300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 13 ⟨7, 113971, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38301. -/
noncomputable def v38301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 14 ⟨7, 113971, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38302. -/
noncomputable def v38302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 15 ⟨7, 113971, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38303. -/
noncomputable def v38303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 16 ⟨7, 113971, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38304. -/
noncomputable def v38304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 17 ⟨7, 113971, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38305. -/
noncomputable def v38305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 18 ⟨7, 113971, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38306. -/
noncomputable def v38306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 19 ⟨7, 113971, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38307. -/
noncomputable def v38307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 20 ⟨7, 113971, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38308. -/
noncomputable def v38308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 21 ⟨7, 113971, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38309. -/
noncomputable def v38309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 22 ⟨7, 113971, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38310. -/
noncomputable def v38310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 23 ⟨7, 113971, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38311. -/
noncomputable def v38311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 24 ⟨7, 113971, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38312. -/
noncomputable def v38312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 25 ⟨7, 113971, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38313. -/
noncomputable def v38313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 26 ⟨7, 113971, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38314. -/
noncomputable def v38314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 27 ⟨7, 113971, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38315. -/
noncomputable def v38315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 28 ⟨7, 113971, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38316. -/
noncomputable def v38316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 29 ⟨7, 113971, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38317. -/
noncomputable def v38317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 30 ⟨7, 113971, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38318. -/
noncomputable def v38318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 31 ⟨7, 113971, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38319. -/
noncomputable def v38319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 32 ⟨7, 113971, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38320. -/
noncomputable def v38320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 33 ⟨7, 113971, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38321. -/
noncomputable def v38321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 34 ⟨7, 113971, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38322. -/
noncomputable def v38322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 35 ⟨7, 113971, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38323. -/
noncomputable def v38323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 36 ⟨7, 113971, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38324. -/
noncomputable def v38324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 37 ⟨7, 113971, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38325. -/
noncomputable def v38325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 38 ⟨7, 113971, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38326. -/
noncomputable def v38326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 39 ⟨7, 113971, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38327. -/
noncomputable def v38327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 40 ⟨7, 113971, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38328. -/
noncomputable def v38328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 41 ⟨7, 113971, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38329. -/
noncomputable def v38329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 42 ⟨7, 113971, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38330. -/
noncomputable def v38330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 43 ⟨7, 113971, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38331. -/
noncomputable def v38331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 44 ⟨7, 113971, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38332. -/
noncomputable def v38332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 45 ⟨7, 113971, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38333. -/
noncomputable def v38333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 46 ⟨7, 113971, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38334. -/
noncomputable def v38334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 47 ⟨7, 113971, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38335. -/
noncomputable def v38335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 48 ⟨7, 113971, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38336. -/
noncomputable def v38336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 49 ⟨7, 113971, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38337. -/
noncomputable def v38337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 50 ⟨7, 113971, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38338. -/
noncomputable def v38338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 51 ⟨7, 113971, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38339. -/
noncomputable def v38339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 52 ⟨7, 113971, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38340. -/
noncomputable def v38340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 53 ⟨7, 113971, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38341. -/
noncomputable def v38341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 54 ⟨7, 113971, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38342. -/
noncomputable def v38342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 55 ⟨7, 113971, 11, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38343. -/
noncomputable def v38343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 56 ⟨7, 113971, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38344. -/
noncomputable def v38344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 57 ⟨7, 113971, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38345. -/
noncomputable def v38345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 58 ⟨7, 113971, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38346. -/
noncomputable def v38346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 59 ⟨7, 113971, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38347. -/
noncomputable def v38347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 60 ⟨7, 113971, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38348. -/
noncomputable def v38348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 61 ⟨7, 113971, 13, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38349. -/
noncomputable def v38349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 62 ⟨7, 113971, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38350. -/
noncomputable def v38350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 63 ⟨7, 113971, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38351. -/
noncomputable def v38351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 64 ⟨7, 113971, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38352. -/
noncomputable def v38352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113971 group7_113971_valid 65 ⟨7, 113971, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 113974. -/
noncomputable def group7Mask113974 : List PatternKey := [⟨7, 113974, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 113974, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113974, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113974, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113974, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113974, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113974, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113974, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113974, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113974, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113974, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113974, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113974, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113974, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113974, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113974, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113974, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113974, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113974, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113974, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113974, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113974, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_113974_valid : ∀ k ∈ group7Mask113974, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (113974 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 38353. -/
noncomputable def v38353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 0 ⟨7, 113974, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38354. -/
noncomputable def v38354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 1 ⟨7, 113974, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38355. -/
noncomputable def v38355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 2 ⟨7, 113974, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38356. -/
noncomputable def v38356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 3 ⟨7, 113974, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38357. -/
noncomputable def v38357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 4 ⟨7, 113974, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38358. -/
noncomputable def v38358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 5 ⟨7, 113974, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38359. -/
noncomputable def v38359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 6 ⟨7, 113974, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38360. -/
noncomputable def v38360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 7 ⟨7, 113974, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38361. -/
noncomputable def v38361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 8 ⟨7, 113974, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38362. -/
noncomputable def v38362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 9 ⟨7, 113974, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38363. -/
noncomputable def v38363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 10 ⟨7, 113974, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38364. -/
noncomputable def v38364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 11 ⟨7, 113974, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38365. -/
noncomputable def v38365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 12 ⟨7, 113974, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38366. -/
noncomputable def v38366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 13 ⟨7, 113974, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38367. -/
noncomputable def v38367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 14 ⟨7, 113974, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38368. -/
noncomputable def v38368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 15 ⟨7, 113974, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38369. -/
noncomputable def v38369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 16 ⟨7, 113974, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38370. -/
noncomputable def v38370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 17 ⟨7, 113974, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38371. -/
noncomputable def v38371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 18 ⟨7, 113974, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38372. -/
noncomputable def v38372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 19 ⟨7, 113974, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38373. -/
noncomputable def v38373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 20 ⟨7, 113974, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38374. -/
noncomputable def v38374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 21 ⟨7, 113974, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38375. -/
noncomputable def v38375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 22 ⟨7, 113974, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38376. -/
noncomputable def v38376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 23 ⟨7, 113974, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38377. -/
noncomputable def v38377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 24 ⟨7, 113974, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38378. -/
noncomputable def v38378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 25 ⟨7, 113974, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38379. -/
noncomputable def v38379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 26 ⟨7, 113974, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38380. -/
noncomputable def v38380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 27 ⟨7, 113974, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38381. -/
noncomputable def v38381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 28 ⟨7, 113974, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38382. -/
noncomputable def v38382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 29 ⟨7, 113974, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38383. -/
noncomputable def v38383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 30 ⟨7, 113974, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38384. -/
noncomputable def v38384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 31 ⟨7, 113974, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38385. -/
noncomputable def v38385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 32 ⟨7, 113974, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38386. -/
noncomputable def v38386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 33 ⟨7, 113974, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38387. -/
noncomputable def v38387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 34 ⟨7, 113974, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38388. -/
noncomputable def v38388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 35 ⟨7, 113974, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38389. -/
noncomputable def v38389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 36 ⟨7, 113974, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38390. -/
noncomputable def v38390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 37 ⟨7, 113974, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38391. -/
noncomputable def v38391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 38 ⟨7, 113974, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38392. -/
noncomputable def v38392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 39 ⟨7, 113974, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38393. -/
noncomputable def v38393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 40 ⟨7, 113974, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38394. -/
noncomputable def v38394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113974 group7_113974_valid 41 ⟨7, 113974, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
end EN.Certificate.SharedKeys
