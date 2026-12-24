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
/-- The canonical keys on 7 active vertices and adjacency mask 522239. -/
noncomputable def group7Mask522239 : List PatternKey := [⟨7, 522239, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 522239, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522239, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522239, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522239, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522239, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522239, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522239, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522239, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522239, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522239, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522239, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522239, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522239, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522239, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522239, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522239, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522239, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522239, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522239, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 12, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522239, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522239, 14, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522239, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_522239_valid : ∀ k ∈ group7Mask522239, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (522239 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 47799. -/
noncomputable def v47799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 0 ⟨7, 522239, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47800. -/
noncomputable def v47800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 1 ⟨7, 522239, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47801. -/
noncomputable def v47801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 2 ⟨7, 522239, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47802. -/
noncomputable def v47802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 3 ⟨7, 522239, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47803. -/
noncomputable def v47803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 4 ⟨7, 522239, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47804. -/
noncomputable def v47804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 5 ⟨7, 522239, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47805. -/
noncomputable def v47805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 6 ⟨7, 522239, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47806. -/
noncomputable def v47806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 7 ⟨7, 522239, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47807. -/
noncomputable def v47807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 8 ⟨7, 522239, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47808. -/
noncomputable def v47808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 9 ⟨7, 522239, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47809. -/
noncomputable def v47809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 10 ⟨7, 522239, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47810. -/
noncomputable def v47810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 11 ⟨7, 522239, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47811. -/
noncomputable def v47811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 12 ⟨7, 522239, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47812. -/
noncomputable def v47812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 13 ⟨7, 522239, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47813. -/
noncomputable def v47813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 14 ⟨7, 522239, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47814. -/
noncomputable def v47814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 15 ⟨7, 522239, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47815. -/
noncomputable def v47815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 16 ⟨7, 522239, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47816. -/
noncomputable def v47816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 17 ⟨7, 522239, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47817. -/
noncomputable def v47817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 18 ⟨7, 522239, 1, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47818. -/
noncomputable def v47818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 19 ⟨7, 522239, 1, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47819. -/
noncomputable def v47819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 20 ⟨7, 522239, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47820. -/
noncomputable def v47820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 21 ⟨7, 522239, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47821. -/
noncomputable def v47821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 22 ⟨7, 522239, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47822. -/
noncomputable def v47822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 23 ⟨7, 522239, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47823. -/
noncomputable def v47823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 24 ⟨7, 522239, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47824. -/
noncomputable def v47824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 25 ⟨7, 522239, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47825. -/
noncomputable def v47825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 26 ⟨7, 522239, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47826. -/
noncomputable def v47826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 27 ⟨7, 522239, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47827. -/
noncomputable def v47827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 28 ⟨7, 522239, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47828. -/
noncomputable def v47828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 29 ⟨7, 522239, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47829. -/
noncomputable def v47829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 30 ⟨7, 522239, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47830. -/
noncomputable def v47830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 31 ⟨7, 522239, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47831. -/
noncomputable def v47831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 32 ⟨7, 522239, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47832. -/
noncomputable def v47832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 33 ⟨7, 522239, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47833. -/
noncomputable def v47833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 34 ⟨7, 522239, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47834. -/
noncomputable def v47834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 35 ⟨7, 522239, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47835. -/
noncomputable def v47835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 36 ⟨7, 522239, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47836. -/
noncomputable def v47836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 37 ⟨7, 522239, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47837. -/
noncomputable def v47837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 38 ⟨7, 522239, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47838. -/
noncomputable def v47838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 39 ⟨7, 522239, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47839. -/
noncomputable def v47839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 40 ⟨7, 522239, 12, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47840. -/
noncomputable def v47840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 41 ⟨7, 522239, 12, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47841. -/
noncomputable def v47841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 42 ⟨7, 522239, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47842. -/
noncomputable def v47842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 43 ⟨7, 522239, 14, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47843. -/
noncomputable def v47843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 44 ⟨7, 522239, 14, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47844. -/
noncomputable def v47844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522239 group7_522239_valid 45 ⟨7, 522239, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 524287. -/
noncomputable def group7Mask524287 : List PatternKey := [⟨7, 524287, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 524287, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    524287, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    524287, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    524287, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    524287, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    524287, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    524287, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    524287, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    524287, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_524287_valid : ∀ k ∈ group7Mask524287, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (524287 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 47845. -/
noncomputable def v47845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask524287 group7_524287_valid 0 ⟨7, 524287, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47846. -/
noncomputable def v47846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask524287 group7_524287_valid 1 ⟨7, 524287, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47847. -/
noncomputable def v47847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask524287 group7_524287_valid 2 ⟨7, 524287, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47848. -/
noncomputable def v47848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask524287 group7_524287_valid 3 ⟨7, 524287, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47849. -/
noncomputable def v47849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask524287 group7_524287_valid 4 ⟨7, 524287, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47850. -/
noncomputable def v47850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask524287 group7_524287_valid 5 ⟨7, 524287, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47851. -/
noncomputable def v47851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask524287 group7_524287_valid 6 ⟨7, 524287, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47852. -/
noncomputable def v47852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask524287 group7_524287_valid 7 ⟨7, 524287, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47853. -/
noncomputable def v47853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask524287 group7_524287_valid 8 ⟨7, 524287, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47854. -/
noncomputable def v47854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask524287 group7_524287_valid 9 ⟨7, 524287, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47855. -/
noncomputable def v47855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask524287 group7_524287_valid 10 ⟨7, 524287, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47856. -/
noncomputable def v47856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask524287 group7_524287_valid 11 ⟨7, 524287, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47857. -/
noncomputable def v47857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask524287 group7_524287_valid 12 ⟨7, 524287, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47858. -/
noncomputable def v47858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask524287 group7_524287_valid 13 ⟨7, 524287, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47859. -/
noncomputable def v47859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask524287 group7_524287_valid 14 ⟨7, 524287, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47860. -/
noncomputable def v47860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask524287 group7_524287_valid 15 ⟨7, 524287, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47861. -/
noncomputable def v47861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask524287 group7_524287_valid 16 ⟨7, 524287, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47862. -/
noncomputable def v47862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask524287 group7_524287_valid 17 ⟨7, 524287, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47863. -/
noncomputable def v47863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask524287 group7_524287_valid 18 ⟨7, 524287, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
end EN.Certificate.SharedKeys
