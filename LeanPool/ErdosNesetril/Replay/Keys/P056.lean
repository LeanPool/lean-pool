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
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048892

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The canonical keys on 7 active vertices and adjacency mask 48886. -/
noncomputable def group7Mask48886 : List PatternKey := [⟨7, 48886, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48886, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48886, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886,
    1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 1, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 1, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 1, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48886, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48886, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48886, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886,
    2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 2, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 4, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48886, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48886, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 4, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48886, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48886, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886,
    5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 5, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 5, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 11, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48886, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 11, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48886, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48886, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48886, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 15, 15, #[0, 0, 0, 0, 0, 0, 0
    ]⟩]
theorem group7_48886_valid : ∀ k ∈ group7Mask48886, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48886 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 33831. -/
noncomputable def v33831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 0 ⟨7, 48886, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33832. -/
noncomputable def v33832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 1 ⟨7, 48886, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33833. -/
noncomputable def v33833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 2 ⟨7, 48886, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33834. -/
noncomputable def v33834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 3 ⟨7, 48886, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33835. -/
noncomputable def v33835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 4 ⟨7, 48886, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33836. -/
noncomputable def v33836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 5 ⟨7, 48886, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33837. -/
noncomputable def v33837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 6 ⟨7, 48886, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33838. -/
noncomputable def v33838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 7 ⟨7, 48886, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33839. -/
noncomputable def v33839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 8 ⟨7, 48886, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33840. -/
noncomputable def v33840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 9 ⟨7, 48886, 1, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33841. -/
noncomputable def v33841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 10 ⟨7, 48886, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33842. -/
noncomputable def v33842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 11 ⟨7, 48886, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33843. -/
noncomputable def v33843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 12 ⟨7, 48886, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33844. -/
noncomputable def v33844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 13 ⟨7, 48886, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33845. -/
noncomputable def v33845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 14 ⟨7, 48886, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33846. -/
noncomputable def v33846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 15 ⟨7, 48886, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33847. -/
noncomputable def v33847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 16 ⟨7, 48886, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33848. -/
noncomputable def v33848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 17 ⟨7, 48886, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33849. -/
noncomputable def v33849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 18 ⟨7, 48886, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33850. -/
noncomputable def v33850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 19 ⟨7, 48886, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33851. -/
noncomputable def v33851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 20 ⟨7, 48886, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33852. -/
noncomputable def v33852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 21 ⟨7, 48886, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33853. -/
noncomputable def v33853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 22 ⟨7, 48886, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33854. -/
noncomputable def v33854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 23 ⟨7, 48886, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33855. -/
noncomputable def v33855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 24 ⟨7, 48886, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33856. -/
noncomputable def v33856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 25 ⟨7, 48886, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33857. -/
noncomputable def v33857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 26 ⟨7, 48886, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33858. -/
noncomputable def v33858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 27 ⟨7, 48886, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33859. -/
noncomputable def v33859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 28 ⟨7, 48886, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33860. -/
noncomputable def v33860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 29 ⟨7, 48886, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33861. -/
noncomputable def v33861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 30 ⟨7, 48886, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33862. -/
noncomputable def v33862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 31 ⟨7, 48886, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33863. -/
noncomputable def v33863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 32 ⟨7, 48886, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33864. -/
noncomputable def v33864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 33 ⟨7, 48886, 5, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33865. -/
noncomputable def v33865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 34 ⟨7, 48886, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33866. -/
noncomputable def v33866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 35 ⟨7, 48886, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33867. -/
noncomputable def v33867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 36 ⟨7, 48886, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33868. -/
noncomputable def v33868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 37 ⟨7, 48886, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33869. -/
noncomputable def v33869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 38 ⟨7, 48886, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33870. -/
noncomputable def v33870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 39 ⟨7, 48886, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33871. -/
noncomputable def v33871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 40 ⟨7, 48886, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33872. -/
noncomputable def v33872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 41 ⟨7, 48886, 12, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33873. -/
noncomputable def v33873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 42 ⟨7, 48886, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33874. -/
noncomputable def v33874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 43 ⟨7, 48886, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33875. -/
noncomputable def v33875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 44 ⟨7, 48886, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33876. -/
noncomputable def v33876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48886 group7_48886_valid 45 ⟨7, 48886, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48887. -/
noncomputable def group7Mask48887 : List PatternKey := [⟨7, 48887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48887, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48887, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887,
    0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 0, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 1, 1, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48887, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48887, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 48887, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48887, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887,
    1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 1, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 2, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48887, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48887, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 48887, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48887, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887,
    4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 4, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 4, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48887, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48887, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 48887, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48887, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48887, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48887, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48887, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48887, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_48887_valid : ∀ k ∈ group7Mask48887, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48887 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 33877. -/
noncomputable def v33877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 0 ⟨7, 48887, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33878. -/
noncomputable def v33878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 1 ⟨7, 48887, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33879. -/
noncomputable def v33879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 2 ⟨7, 48887, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33880. -/
noncomputable def v33880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 3 ⟨7, 48887, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33881. -/
noncomputable def v33881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 4 ⟨7, 48887, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33882. -/
noncomputable def v33882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 5 ⟨7, 48887, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33883. -/
noncomputable def v33883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 6 ⟨7, 48887, 0, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33884. -/
noncomputable def v33884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 7 ⟨7, 48887, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33885. -/
noncomputable def v33885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 8 ⟨7, 48887, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33886. -/
noncomputable def v33886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 9 ⟨7, 48887, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33887. -/
noncomputable def v33887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 10 ⟨7, 48887, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33888. -/
noncomputable def v33888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 11 ⟨7, 48887, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33889. -/
noncomputable def v33889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 12 ⟨7, 48887, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33890. -/
noncomputable def v33890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 13 ⟨7, 48887, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33891. -/
noncomputable def v33891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 14 ⟨7, 48887, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33892. -/
noncomputable def v33892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 15 ⟨7, 48887, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33893. -/
noncomputable def v33893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 16 ⟨7, 48887, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33894. -/
noncomputable def v33894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 17 ⟨7, 48887, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33895. -/
noncomputable def v33895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 18 ⟨7, 48887, 1, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33896. -/
noncomputable def v33896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 19 ⟨7, 48887, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33897. -/
noncomputable def v33897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 20 ⟨7, 48887, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33898. -/
noncomputable def v33898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 21 ⟨7, 48887, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33899. -/
noncomputable def v33899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 22 ⟨7, 48887, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33900. -/
noncomputable def v33900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 23 ⟨7, 48887, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33901. -/
noncomputable def v33901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 24 ⟨7, 48887, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33902. -/
noncomputable def v33902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 25 ⟨7, 48887, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33903. -/
noncomputable def v33903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 26 ⟨7, 48887, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33904. -/
noncomputable def v33904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 27 ⟨7, 48887, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33905. -/
noncomputable def v33905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 28 ⟨7, 48887, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33906. -/
noncomputable def v33906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 29 ⟨7, 48887, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33907. -/
noncomputable def v33907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 30 ⟨7, 48887, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33908. -/
noncomputable def v33908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 31 ⟨7, 48887, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33909. -/
noncomputable def v33909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 32 ⟨7, 48887, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33910. -/
noncomputable def v33910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 33 ⟨7, 48887, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33911. -/
noncomputable def v33911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 34 ⟨7, 48887, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33912. -/
noncomputable def v33912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 35 ⟨7, 48887, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33913. -/
noncomputable def v33913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 36 ⟨7, 48887, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33914. -/
noncomputable def v33914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 37 ⟨7, 48887, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33915. -/
noncomputable def v33915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 38 ⟨7, 48887, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33916. -/
noncomputable def v33916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 39 ⟨7, 48887, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33917. -/
noncomputable def v33917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 40 ⟨7, 48887, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33918. -/
noncomputable def v33918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 41 ⟨7, 48887, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33919. -/
noncomputable def v33919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 42 ⟨7, 48887, 5, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33920. -/
noncomputable def v33920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 43 ⟨7, 48887, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33921. -/
noncomputable def v33921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 44 ⟨7, 48887, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33922. -/
noncomputable def v33922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 45 ⟨7, 48887, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33923. -/
noncomputable def v33923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 46 ⟨7, 48887, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33924. -/
noncomputable def v33924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 47 ⟨7, 48887, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33925. -/
noncomputable def v33925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 48 ⟨7, 48887, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33926. -/
noncomputable def v33926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 49 ⟨7, 48887, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33927. -/
noncomputable def v33927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 50 ⟨7, 48887, 12, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33928. -/
noncomputable def v33928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 51 ⟨7, 48887, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33929. -/
noncomputable def v33929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 52 ⟨7, 48887, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33930. -/
noncomputable def v33930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 53 ⟨7, 48887, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33931. -/
noncomputable def v33931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48887 group7_48887_valid 54 ⟨7, 48887, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48890. -/
noncomputable def group7Mask48890 : List PatternKey := [⟨7, 48890, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48890, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48890, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890,
    1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 1, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 1, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 1, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48890, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 3, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48890, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48890, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890,
    3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 3, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 4, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48890, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48890, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 4, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48890, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48890, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890,
    5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 5, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 5, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 11, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48890, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 11, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48890, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 13, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48890, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_48890_valid : ∀ k ∈ group7Mask48890, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48890 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 33932. -/
noncomputable def v33932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 0 ⟨7, 48890, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33933. -/
noncomputable def v33933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 1 ⟨7, 48890, 1, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33934. -/
noncomputable def v33934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 2 ⟨7, 48890, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33935. -/
noncomputable def v33935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 3 ⟨7, 48890, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33936. -/
noncomputable def v33936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 4 ⟨7, 48890, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33937. -/
noncomputable def v33937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 5 ⟨7, 48890, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33938. -/
noncomputable def v33938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 6 ⟨7, 48890, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33939. -/
noncomputable def v33939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 7 ⟨7, 48890, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33940. -/
noncomputable def v33940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 8 ⟨7, 48890, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33941. -/
noncomputable def v33941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 9 ⟨7, 48890, 1, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33942. -/
noncomputable def v33942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 10 ⟨7, 48890, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33943. -/
noncomputable def v33943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 11 ⟨7, 48890, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33944. -/
noncomputable def v33944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 12 ⟨7, 48890, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33945. -/
noncomputable def v33945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 13 ⟨7, 48890, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33946. -/
noncomputable def v33946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 14 ⟨7, 48890, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33947. -/
noncomputable def v33947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 15 ⟨7, 48890, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33948. -/
noncomputable def v33948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 16 ⟨7, 48890, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33949. -/
noncomputable def v33949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 17 ⟨7, 48890, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33950. -/
noncomputable def v33950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 18 ⟨7, 48890, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33951. -/
noncomputable def v33951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 19 ⟨7, 48890, 3, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33952. -/
noncomputable def v33952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 20 ⟨7, 48890, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33953. -/
noncomputable def v33953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 21 ⟨7, 48890, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33954. -/
noncomputable def v33954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 22 ⟨7, 48890, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33955. -/
noncomputable def v33955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 23 ⟨7, 48890, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33956. -/
noncomputable def v33956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 24 ⟨7, 48890, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33957. -/
noncomputable def v33957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 25 ⟨7, 48890, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33958. -/
noncomputable def v33958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 26 ⟨7, 48890, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33959. -/
noncomputable def v33959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 27 ⟨7, 48890, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33960. -/
noncomputable def v33960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 28 ⟨7, 48890, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33961. -/
noncomputable def v33961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 29 ⟨7, 48890, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33962. -/
noncomputable def v33962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 30 ⟨7, 48890, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33963. -/
noncomputable def v33963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 31 ⟨7, 48890, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33964. -/
noncomputable def v33964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 32 ⟨7, 48890, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33965. -/
noncomputable def v33965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 33 ⟨7, 48890, 5, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33966. -/
noncomputable def v33966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 34 ⟨7, 48890, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33967. -/
noncomputable def v33967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 35 ⟨7, 48890, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33968. -/
noncomputable def v33968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 36 ⟨7, 48890, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33969. -/
noncomputable def v33969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 37 ⟨7, 48890, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33970. -/
noncomputable def v33970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 38 ⟨7, 48890, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33971. -/
noncomputable def v33971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 39 ⟨7, 48890, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33972. -/
noncomputable def v33972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 40 ⟨7, 48890, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33973. -/
noncomputable def v33973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 41 ⟨7, 48890, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33974. -/
noncomputable def v33974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48890 group7_48890_valid 42 ⟨7, 48890, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48891. -/
noncomputable def group7Mask48891 : List PatternKey := [⟨7, 48891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48891, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48891, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891,
    0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 0, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 1, 3, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48891, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48891, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 48891, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48891, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891,
    1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 3, 3,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 3, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48891, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48891, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 3, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48891, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48891, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891,
    4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 4, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 4, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 4, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48891, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 5, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48891, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48891, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48891, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48891, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_48891_valid : ∀ k ∈ group7Mask48891, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48891 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 33975. -/
noncomputable def v33975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 0 ⟨7, 48891, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33976. -/
noncomputable def v33976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 1 ⟨7, 48891, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33977. -/
noncomputable def v33977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 2 ⟨7, 48891, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33978. -/
noncomputable def v33978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 3 ⟨7, 48891, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33979. -/
noncomputable def v33979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 4 ⟨7, 48891, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33980. -/
noncomputable def v33980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 5 ⟨7, 48891, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33981. -/
noncomputable def v33981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 6 ⟨7, 48891, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33982. -/
noncomputable def v33982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 7 ⟨7, 48891, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33983. -/
noncomputable def v33983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 8 ⟨7, 48891, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33984. -/
noncomputable def v33984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 9 ⟨7, 48891, 1, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33985. -/
noncomputable def v33985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 10 ⟨7, 48891, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33986. -/
noncomputable def v33986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 11 ⟨7, 48891, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33987. -/
noncomputable def v33987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 12 ⟨7, 48891, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33988. -/
noncomputable def v33988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 13 ⟨7, 48891, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33989. -/
noncomputable def v33989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 14 ⟨7, 48891, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33990. -/
noncomputable def v33990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 15 ⟨7, 48891, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33991. -/
noncomputable def v33991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 16 ⟨7, 48891, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33992. -/
noncomputable def v33992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 17 ⟨7, 48891, 1, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33993. -/
noncomputable def v33993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 18 ⟨7, 48891, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33994. -/
noncomputable def v33994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 19 ⟨7, 48891, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33995. -/
noncomputable def v33995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 20 ⟨7, 48891, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33996. -/
noncomputable def v33996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 21 ⟨7, 48891, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33997. -/
noncomputable def v33997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 22 ⟨7, 48891, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33998. -/
noncomputable def v33998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 23 ⟨7, 48891, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33999. -/
noncomputable def v33999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 24 ⟨7, 48891, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34000. -/
noncomputable def v34000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 25 ⟨7, 48891, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34001. -/
noncomputable def v34001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 26 ⟨7, 48891, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34002. -/
noncomputable def v34002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 27 ⟨7, 48891, 3, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34003. -/
noncomputable def v34003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 28 ⟨7, 48891, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34004. -/
noncomputable def v34004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 29 ⟨7, 48891, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34005. -/
noncomputable def v34005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 30 ⟨7, 48891, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34006. -/
noncomputable def v34006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 31 ⟨7, 48891, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34007. -/
noncomputable def v34007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 32 ⟨7, 48891, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34008. -/
noncomputable def v34008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 33 ⟨7, 48891, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34009. -/
noncomputable def v34009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 34 ⟨7, 48891, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34010. -/
noncomputable def v34010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 35 ⟨7, 48891, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34011. -/
noncomputable def v34011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 36 ⟨7, 48891, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34012. -/
noncomputable def v34012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 37 ⟨7, 48891, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34013. -/
noncomputable def v34013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 38 ⟨7, 48891, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34014. -/
noncomputable def v34014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 39 ⟨7, 48891, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34015. -/
noncomputable def v34015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 40 ⟨7, 48891, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34016. -/
noncomputable def v34016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 41 ⟨7, 48891, 5, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34017. -/
noncomputable def v34017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 42 ⟨7, 48891, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34018. -/
noncomputable def v34018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 43 ⟨7, 48891, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34019. -/
noncomputable def v34019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 44 ⟨7, 48891, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34020. -/
noncomputable def v34020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 45 ⟨7, 48891, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34021. -/
noncomputable def v34021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 46 ⟨7, 48891, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34022. -/
noncomputable def v34022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 47 ⟨7, 48891, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34023. -/
noncomputable def v34023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 48 ⟨7, 48891, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34024. -/
noncomputable def v34024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 49 ⟨7, 48891, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34025. -/
noncomputable def v34025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48891 group7_48891_valid 50 ⟨7, 48891, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34026. -/
noncomputable def v34026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 0 ⟨7, 48892, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34027. -/
noncomputable def v34027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 1 ⟨7, 48892, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34028. -/
noncomputable def v34028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 2 ⟨7, 48892, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34029. -/
noncomputable def v34029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 3 ⟨7, 48892, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34030. -/
noncomputable def v34030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 4 ⟨7, 48892, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34031. -/
noncomputable def v34031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 5 ⟨7, 48892, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34032. -/
noncomputable def v34032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 6 ⟨7, 48892, 2, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34033. -/
noncomputable def v34033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 7 ⟨7, 48892, 2, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34034. -/
noncomputable def v34034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 8 ⟨7, 48892, 2, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34035. -/
noncomputable def v34035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 9 ⟨7, 48892, 2, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34036. -/
noncomputable def v34036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 10 ⟨7, 48892, 2, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34037. -/
noncomputable def v34037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 11 ⟨7, 48892, 2, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34038. -/
noncomputable def v34038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 12 ⟨7, 48892, 3, 3, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34039. -/
noncomputable def v34039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 13 ⟨7, 48892, 3, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34040. -/
noncomputable def v34040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 14 ⟨7, 48892, 3, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34041. -/
noncomputable def v34041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 15 ⟨7, 48892, 3, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34042. -/
noncomputable def v34042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 16 ⟨7, 48892, 3, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34043. -/
noncomputable def v34043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 17 ⟨7, 48892, 3, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34044. -/
noncomputable def v34044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 18 ⟨7, 48892, 3, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34045. -/
noncomputable def v34045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 19 ⟨7, 48892, 3, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34046. -/
noncomputable def v34046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 20 ⟨7, 48892, 3, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34047. -/
noncomputable def v34047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 21 ⟨7, 48892, 3, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34048. -/
noncomputable def v34048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 22 ⟨7, 48892, 3, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34049. -/
noncomputable def v34049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 23 ⟨7, 48892, 4, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34050. -/
noncomputable def v34050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 24 ⟨7, 48892, 4, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34051. -/
noncomputable def v34051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 25 ⟨7, 48892, 4, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34052. -/
noncomputable def v34052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 26 ⟨7, 48892, 4, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34053. -/
noncomputable def v34053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 27 ⟨7, 48892, 4, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34054. -/
noncomputable def v34054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 28 ⟨7, 48892, 4, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34055. -/
noncomputable def v34055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 29 ⟨7, 48892, 4, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34056. -/
noncomputable def v34056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 30 ⟨7, 48892, 4, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34057. -/
noncomputable def v34057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 31 ⟨7, 48892, 4, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34058. -/
noncomputable def v34058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 32 ⟨7, 48892, 4, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34059. -/
noncomputable def v34059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 33 ⟨7, 48892, 5, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34060. -/
noncomputable def v34060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 34 ⟨7, 48892, 5, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34061. -/
noncomputable def v34061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 35 ⟨7, 48892, 5, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34062. -/
noncomputable def v34062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 36 ⟨7, 48892, 5, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34063. -/
noncomputable def v34063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 37 ⟨7, 48892, 5, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34064. -/
noncomputable def v34064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 38 ⟨7, 48892, 5, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34065. -/
noncomputable def v34065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 39 ⟨7, 48892, 5, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34066. -/
noncomputable def v34066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 40 ⟨7, 48892, 5, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34067. -/
noncomputable def v34067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 41 ⟨7, 48892, 5, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34068. -/
noncomputable def v34068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 42 ⟨7, 48892, 6, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34069. -/
noncomputable def v34069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 43 ⟨7, 48892, 6, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34070. -/
noncomputable def v34070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 44 ⟨7, 48892, 6, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34071. -/
noncomputable def v34071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 45 ⟨7, 48892, 6, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34072. -/
noncomputable def v34072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 46 ⟨7, 48892, 6, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34073. -/
noncomputable def v34073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 47 ⟨7, 48892, 6, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34074. -/
noncomputable def v34074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 48 ⟨7, 48892, 6, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34075. -/
noncomputable def v34075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 49 ⟨7, 48892, 6, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34076. -/
noncomputable def v34076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 50 ⟨7, 48892, 7, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34077. -/
noncomputable def v34077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 51 ⟨7, 48892, 7, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34078. -/
noncomputable def v34078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 52 ⟨7, 48892, 7, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34079. -/
noncomputable def v34079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 53 ⟨7, 48892, 7, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34080. -/
noncomputable def v34080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 54 ⟨7, 48892, 7, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34081. -/
noncomputable def v34081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 55 ⟨7, 48892, 7, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34082. -/
noncomputable def v34082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 56 ⟨7, 48892, 7, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34083. -/
noncomputable def v34083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 57 ⟨7, 48892, 9, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34084. -/
noncomputable def v34084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 58 ⟨7, 48892, 9, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34085. -/
noncomputable def v34085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 59 ⟨7, 48892, 9, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34086. -/
noncomputable def v34086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 60 ⟨7, 48892, 9, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34087. -/
noncomputable def v34087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 61 ⟨7, 48892, 9, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34088. -/
noncomputable def v34088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 62 ⟨7, 48892, 9, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34089. -/
noncomputable def v34089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 63 ⟨7, 48892, 10, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34090. -/
noncomputable def v34090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 64 ⟨7, 48892, 10, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34091. -/
noncomputable def v34091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 65 ⟨7, 48892, 10, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34092. -/
noncomputable def v34092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 66 ⟨7, 48892, 10, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34093. -/
noncomputable def v34093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 67 ⟨7, 48892, 10, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34094. -/
noncomputable def v34094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 68 ⟨7, 48892, 11, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34095. -/
noncomputable def v34095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 69 ⟨7, 48892, 11, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34096. -/
noncomputable def v34096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 70 ⟨7, 48892, 11, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34097. -/
noncomputable def v34097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 71 ⟨7, 48892, 11, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34098. -/
noncomputable def v34098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 72 ⟨7, 48892, 12, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34099. -/
noncomputable def v34099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 73 ⟨7, 48892, 12, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34100. -/
noncomputable def v34100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 74 ⟨7, 48892, 12, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34101. -/
noncomputable def v34101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 75 ⟨7, 48892, 13, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34102. -/
noncomputable def v34102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 76 ⟨7, 48892, 13, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34103. -/
noncomputable def v34103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892
    EN.Certificate.ReplayTargetKeys.Mask0048892.keys48892_valid 77 ⟨7, 48892, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48893. -/
noncomputable def group7Mask48893 : List PatternKey := [⟨7, 48893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48893, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893,
    0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 0, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 0, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48893, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48893, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 2, 2, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 48893, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893,
    2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 2, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 2, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 2, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 3, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48893, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48893, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893,
    3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 3, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 3, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48893, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 4, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48893, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48893, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893,
    4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 5, 5,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 5, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48893, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48893, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 5, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48893, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893,
    6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 6, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 7, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48893, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48893, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48893, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48893, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48893, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893,
    9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 10,
    10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 10, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 10, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 11, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48893, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 11, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48893, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48893, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 15, 15, #[0, 0, 0, 0, 0, 0, 0
    ]⟩]
theorem group7_48893_valid : ∀ k ∈ group7Mask48893, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48893 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 34104. -/
noncomputable def v34104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 0 ⟨7, 48893, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34105. -/
noncomputable def v34105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 1 ⟨7, 48893, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34106. -/
noncomputable def v34106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 2 ⟨7, 48893, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34107. -/
noncomputable def v34107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 3 ⟨7, 48893, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34108. -/
noncomputable def v34108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 4 ⟨7, 48893, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34109. -/
noncomputable def v34109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 5 ⟨7, 48893, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34110. -/
noncomputable def v34110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 6 ⟨7, 48893, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34111. -/
noncomputable def v34111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 7 ⟨7, 48893, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34112. -/
noncomputable def v34112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 8 ⟨7, 48893, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34113. -/
noncomputable def v34113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 9 ⟨7, 48893, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34114. -/
noncomputable def v34114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 10 ⟨7, 48893, 0, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34115. -/
noncomputable def v34115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 11 ⟨7, 48893, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34116. -/
noncomputable def v34116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 12 ⟨7, 48893, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34117. -/
noncomputable def v34117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 13 ⟨7, 48893, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34118. -/
noncomputable def v34118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 14 ⟨7, 48893, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34119. -/
noncomputable def v34119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 15 ⟨7, 48893, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34120. -/
noncomputable def v34120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 16 ⟨7, 48893, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34121. -/
noncomputable def v34121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 17 ⟨7, 48893, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34122. -/
noncomputable def v34122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 18 ⟨7, 48893, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34123. -/
noncomputable def v34123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 19 ⟨7, 48893, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34124. -/
noncomputable def v34124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 20 ⟨7, 48893, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34125. -/
noncomputable def v34125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 21 ⟨7, 48893, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34126. -/
noncomputable def v34126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 22 ⟨7, 48893, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34127. -/
noncomputable def v34127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 23 ⟨7, 48893, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34128. -/
noncomputable def v34128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 24 ⟨7, 48893, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34129. -/
noncomputable def v34129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 25 ⟨7, 48893, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34130. -/
noncomputable def v34130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 26 ⟨7, 48893, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34131. -/
noncomputable def v34131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 27 ⟨7, 48893, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34132. -/
noncomputable def v34132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 28 ⟨7, 48893, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34133. -/
noncomputable def v34133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 29 ⟨7, 48893, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34134. -/
noncomputable def v34134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 30 ⟨7, 48893, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34135. -/
noncomputable def v34135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 31 ⟨7, 48893, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34136. -/
noncomputable def v34136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 32 ⟨7, 48893, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34137. -/
noncomputable def v34137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 33 ⟨7, 48893, 3, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34138. -/
noncomputable def v34138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 34 ⟨7, 48893, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34139. -/
noncomputable def v34139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 35 ⟨7, 48893, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34140. -/
noncomputable def v34140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 36 ⟨7, 48893, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34141. -/
noncomputable def v34141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 37 ⟨7, 48893, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34142. -/
noncomputable def v34142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 38 ⟨7, 48893, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34143. -/
noncomputable def v34143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 39 ⟨7, 48893, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34144. -/
noncomputable def v34144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 40 ⟨7, 48893, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34145. -/
noncomputable def v34145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 41 ⟨7, 48893, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34146. -/
noncomputable def v34146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 42 ⟨7, 48893, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34147. -/
noncomputable def v34147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 43 ⟨7, 48893, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34148. -/
noncomputable def v34148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 44 ⟨7, 48893, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34149. -/
noncomputable def v34149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 45 ⟨7, 48893, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34150. -/
noncomputable def v34150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 46 ⟨7, 48893, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34151. -/
noncomputable def v34151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 47 ⟨7, 48893, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34152. -/
noncomputable def v34152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 48 ⟨7, 48893, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34153. -/
noncomputable def v34153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 49 ⟨7, 48893, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34154. -/
noncomputable def v34154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 50 ⟨7, 48893, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34155. -/
noncomputable def v34155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 51 ⟨7, 48893, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34156. -/
noncomputable def v34156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 52 ⟨7, 48893, 5, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34157. -/
noncomputable def v34157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 53 ⟨7, 48893, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34158. -/
noncomputable def v34158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 54 ⟨7, 48893, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34159. -/
noncomputable def v34159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 55 ⟨7, 48893, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34160. -/
noncomputable def v34160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 56 ⟨7, 48893, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34161. -/
noncomputable def v34161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 57 ⟨7, 48893, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34162. -/
noncomputable def v34162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 58 ⟨7, 48893, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34163. -/
noncomputable def v34163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 59 ⟨7, 48893, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34164. -/
noncomputable def v34164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 60 ⟨7, 48893, 6, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34165. -/
noncomputable def v34165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 61 ⟨7, 48893, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34166. -/
noncomputable def v34166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 62 ⟨7, 48893, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34167. -/
noncomputable def v34167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 63 ⟨7, 48893, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34168. -/
noncomputable def v34168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 64 ⟨7, 48893, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34169. -/
noncomputable def v34169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 65 ⟨7, 48893, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34170. -/
noncomputable def v34170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 66 ⟨7, 48893, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34171. -/
noncomputable def v34171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 67 ⟨7, 48893, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34172. -/
noncomputable def v34172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 68 ⟨7, 48893, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34173. -/
noncomputable def v34173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 69 ⟨7, 48893, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34174. -/
noncomputable def v34174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 70 ⟨7, 48893, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34175. -/
noncomputable def v34175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 71 ⟨7, 48893, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34176. -/
noncomputable def v34176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 72 ⟨7, 48893, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34177. -/
noncomputable def v34177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 73 ⟨7, 48893, 9, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34178. -/
noncomputable def v34178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 74 ⟨7, 48893, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34179. -/
noncomputable def v34179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 75 ⟨7, 48893, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34180. -/
noncomputable def v34180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 76 ⟨7, 48893, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34181. -/
noncomputable def v34181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 77 ⟨7, 48893, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34182. -/
noncomputable def v34182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 78 ⟨7, 48893, 10, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34183. -/
noncomputable def v34183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 79 ⟨7, 48893, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34184. -/
noncomputable def v34184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 80 ⟨7, 48893, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34185. -/
noncomputable def v34185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 81 ⟨7, 48893, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34186. -/
noncomputable def v34186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 82 ⟨7, 48893, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34187. -/
noncomputable def v34187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 83 ⟨7, 48893, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34188. -/
noncomputable def v34188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 84 ⟨7, 48893, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34189. -/
noncomputable def v34189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 85 ⟨7, 48893, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34190. -/
noncomputable def v34190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 86 ⟨7, 48893, 12, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34191. -/
noncomputable def v34191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 87 ⟨7, 48893, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34192. -/
noncomputable def v34192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 88 ⟨7, 48893, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34193. -/
noncomputable def v34193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 89 ⟨7, 48893, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34194. -/
noncomputable def v34194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48893 group7_48893_valid 90 ⟨7, 48893, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48894. -/
noncomputable def group7Mask48894 : List PatternKey := [⟨7, 48894, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48894, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48894, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894,
    1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 1, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 1, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48894, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48894, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 2, 2, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 48894, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48894, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894,
    2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 2, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 2, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 2, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48894, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 3, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48894, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48894, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894,
    3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 3, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 3, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48894, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 4, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48894, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48894, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894,
    4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 5, 5,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 5, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48894, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 5, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48894, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48894, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48894, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894,
    6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 6, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 7, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48894, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48894, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48894, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48894, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894,
    9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 10,
    10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 10, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 10, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 11, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48894, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 11, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48894, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48894, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48894, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 15, 15, #[0, 0, 0, 0, 0, 0, 0
    ]⟩]
theorem group7_48894_valid : ∀ k ∈ group7Mask48894, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48894 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 34195. -/
noncomputable def v34195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 0 ⟨7, 48894, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34196. -/
noncomputable def v34196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 1 ⟨7, 48894, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34197. -/
noncomputable def v34197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 2 ⟨7, 48894, 1, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34198. -/
noncomputable def v34198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 3 ⟨7, 48894, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34199. -/
noncomputable def v34199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 4 ⟨7, 48894, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34200. -/
noncomputable def v34200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 5 ⟨7, 48894, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34201. -/
noncomputable def v34201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 6 ⟨7, 48894, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34202. -/
noncomputable def v34202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 7 ⟨7, 48894, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34203. -/
noncomputable def v34203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 8 ⟨7, 48894, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34204. -/
noncomputable def v34204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 9 ⟨7, 48894, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34205. -/
noncomputable def v34205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 10 ⟨7, 48894, 1, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34206. -/
noncomputable def v34206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 11 ⟨7, 48894, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34207. -/
noncomputable def v34207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 12 ⟨7, 48894, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34208. -/
noncomputable def v34208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 13 ⟨7, 48894, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34209. -/
noncomputable def v34209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 14 ⟨7, 48894, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34210. -/
noncomputable def v34210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 15 ⟨7, 48894, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34211. -/
noncomputable def v34211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 16 ⟨7, 48894, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34212. -/
noncomputable def v34212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 17 ⟨7, 48894, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34213. -/
noncomputable def v34213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 18 ⟨7, 48894, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34214. -/
noncomputable def v34214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 19 ⟨7, 48894, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34215. -/
noncomputable def v34215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 20 ⟨7, 48894, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34216. -/
noncomputable def v34216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 21 ⟨7, 48894, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34217. -/
noncomputable def v34217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 22 ⟨7, 48894, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34218. -/
noncomputable def v34218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 23 ⟨7, 48894, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34219. -/
noncomputable def v34219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 24 ⟨7, 48894, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34220. -/
noncomputable def v34220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 25 ⟨7, 48894, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34221. -/
noncomputable def v34221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 26 ⟨7, 48894, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34222. -/
noncomputable def v34222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 27 ⟨7, 48894, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34223. -/
noncomputable def v34223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 28 ⟨7, 48894, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34224. -/
noncomputable def v34224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 29 ⟨7, 48894, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34225. -/
noncomputable def v34225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 30 ⟨7, 48894, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34226. -/
noncomputable def v34226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 31 ⟨7, 48894, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34227. -/
noncomputable def v34227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 32 ⟨7, 48894, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34228. -/
noncomputable def v34228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 33 ⟨7, 48894, 3, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34229. -/
noncomputable def v34229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 34 ⟨7, 48894, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34230. -/
noncomputable def v34230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 35 ⟨7, 48894, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34231. -/
noncomputable def v34231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 36 ⟨7, 48894, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34232. -/
noncomputable def v34232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 37 ⟨7, 48894, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34233. -/
noncomputable def v34233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 38 ⟨7, 48894, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34234. -/
noncomputable def v34234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 39 ⟨7, 48894, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34235. -/
noncomputable def v34235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 40 ⟨7, 48894, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34236. -/
noncomputable def v34236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 41 ⟨7, 48894, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34237. -/
noncomputable def v34237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 42 ⟨7, 48894, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34238. -/
noncomputable def v34238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 43 ⟨7, 48894, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34239. -/
noncomputable def v34239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 44 ⟨7, 48894, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34240. -/
noncomputable def v34240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 45 ⟨7, 48894, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34241. -/
noncomputable def v34241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 46 ⟨7, 48894, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34242. -/
noncomputable def v34242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 47 ⟨7, 48894, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34243. -/
noncomputable def v34243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 48 ⟨7, 48894, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34244. -/
noncomputable def v34244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 49 ⟨7, 48894, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34245. -/
noncomputable def v34245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 50 ⟨7, 48894, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34246. -/
noncomputable def v34246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 51 ⟨7, 48894, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34247. -/
noncomputable def v34247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 52 ⟨7, 48894, 5, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34248. -/
noncomputable def v34248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 53 ⟨7, 48894, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34249. -/
noncomputable def v34249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 54 ⟨7, 48894, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34250. -/
noncomputable def v34250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 55 ⟨7, 48894, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34251. -/
noncomputable def v34251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 56 ⟨7, 48894, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34252. -/
noncomputable def v34252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 57 ⟨7, 48894, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34253. -/
noncomputable def v34253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 58 ⟨7, 48894, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34254. -/
noncomputable def v34254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 59 ⟨7, 48894, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34255. -/
noncomputable def v34255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 60 ⟨7, 48894, 6, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34256. -/
noncomputable def v34256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 61 ⟨7, 48894, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34257. -/
noncomputable def v34257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 62 ⟨7, 48894, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34258. -/
noncomputable def v34258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 63 ⟨7, 48894, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34259. -/
noncomputable def v34259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 64 ⟨7, 48894, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34260. -/
noncomputable def v34260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 65 ⟨7, 48894, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34261. -/
noncomputable def v34261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 66 ⟨7, 48894, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34262. -/
noncomputable def v34262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 67 ⟨7, 48894, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34263. -/
noncomputable def v34263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 68 ⟨7, 48894, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34264. -/
noncomputable def v34264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 69 ⟨7, 48894, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34265. -/
noncomputable def v34265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 70 ⟨7, 48894, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34266. -/
noncomputable def v34266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 71 ⟨7, 48894, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34267. -/
noncomputable def v34267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 72 ⟨7, 48894, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34268. -/
noncomputable def v34268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 73 ⟨7, 48894, 9, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34269. -/
noncomputable def v34269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 74 ⟨7, 48894, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34270. -/
noncomputable def v34270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 75 ⟨7, 48894, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34271. -/
noncomputable def v34271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 76 ⟨7, 48894, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34272. -/
noncomputable def v34272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 77 ⟨7, 48894, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34273. -/
noncomputable def v34273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 78 ⟨7, 48894, 10, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34274. -/
noncomputable def v34274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 79 ⟨7, 48894, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34275. -/
noncomputable def v34275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 80 ⟨7, 48894, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34276. -/
noncomputable def v34276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 81 ⟨7, 48894, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34277. -/
noncomputable def v34277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 82 ⟨7, 48894, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34278. -/
noncomputable def v34278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 83 ⟨7, 48894, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34279. -/
noncomputable def v34279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 84 ⟨7, 48894, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34280. -/
noncomputable def v34280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 85 ⟨7, 48894, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34281. -/
noncomputable def v34281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 86 ⟨7, 48894, 12, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34282. -/
noncomputable def v34282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 87 ⟨7, 48894, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34283. -/
noncomputable def v34283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 88 ⟨7, 48894, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34284. -/
noncomputable def v34284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 89 ⟨7, 48894, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34285. -/
noncomputable def v34285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48894 group7_48894_valid 90 ⟨7, 48894, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48895. -/
noncomputable def group7Mask48895 : List PatternKey := [⟨7, 48895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48895, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895,
    0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 0, 7, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 0, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48895, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48895, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 0, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48895, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895,
    1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 1, 7, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 1, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48895, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48895, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 1, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48895, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48895, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895,
    2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 2, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 2, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48895, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 2, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48895, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 48895, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48895, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895,
    3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 3, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 3, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 4, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48895, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 4, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48895, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48895, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895,
    4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 4, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 5, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48895, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48895, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 5, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48895, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48895, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895,
    6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 6, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 6, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 6, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48895, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 7, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48895, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48895, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48895, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895,
    9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 9, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 9, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 10, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48895, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 10, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48895, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48895, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48895, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 12, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 48895, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 48895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_48895_valid : ∀ k ∈ group7Mask48895, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48895 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 34286. -/
noncomputable def v34286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 0 ⟨7, 48895, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34287. -/
noncomputable def v34287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 1 ⟨7, 48895, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34288. -/
noncomputable def v34288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 2 ⟨7, 48895, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34289. -/
noncomputable def v34289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 3 ⟨7, 48895, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34290. -/
noncomputable def v34290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 4 ⟨7, 48895, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34291. -/
noncomputable def v34291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 5 ⟨7, 48895, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34292. -/
noncomputable def v34292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 6 ⟨7, 48895, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34293. -/
noncomputable def v34293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 7 ⟨7, 48895, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34294. -/
noncomputable def v34294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 8 ⟨7, 48895, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34295. -/
noncomputable def v34295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 9 ⟨7, 48895, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34296. -/
noncomputable def v34296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 10 ⟨7, 48895, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34297. -/
noncomputable def v34297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 11 ⟨7, 48895, 0, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34298. -/
noncomputable def v34298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 12 ⟨7, 48895, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34299. -/
noncomputable def v34299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 13 ⟨7, 48895, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34300. -/
noncomputable def v34300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 14 ⟨7, 48895, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34301. -/
noncomputable def v34301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 15 ⟨7, 48895, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34302. -/
noncomputable def v34302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 16 ⟨7, 48895, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34303. -/
noncomputable def v34303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 17 ⟨7, 48895, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34304. -/
noncomputable def v34304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 18 ⟨7, 48895, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34305. -/
noncomputable def v34305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 19 ⟨7, 48895, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34306. -/
noncomputable def v34306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 20 ⟨7, 48895, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34307. -/
noncomputable def v34307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 21 ⟨7, 48895, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34308. -/
noncomputable def v34308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 22 ⟨7, 48895, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34309. -/
noncomputable def v34309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 23 ⟨7, 48895, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34310. -/
noncomputable def v34310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 24 ⟨7, 48895, 1, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34311. -/
noncomputable def v34311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 25 ⟨7, 48895, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34312. -/
noncomputable def v34312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 26 ⟨7, 48895, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34313. -/
noncomputable def v34313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 27 ⟨7, 48895, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34314. -/
noncomputable def v34314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 28 ⟨7, 48895, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34315. -/
noncomputable def v34315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 29 ⟨7, 48895, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34316. -/
noncomputable def v34316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 30 ⟨7, 48895, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34317. -/
noncomputable def v34317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 31 ⟨7, 48895, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34318. -/
noncomputable def v34318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 32 ⟨7, 48895, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34319. -/
noncomputable def v34319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 33 ⟨7, 48895, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34320. -/
noncomputable def v34320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 34 ⟨7, 48895, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34321. -/
noncomputable def v34321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 35 ⟨7, 48895, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34322. -/
noncomputable def v34322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 36 ⟨7, 48895, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34323. -/
noncomputable def v34323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 37 ⟨7, 48895, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34324. -/
noncomputable def v34324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 38 ⟨7, 48895, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34325. -/
noncomputable def v34325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 39 ⟨7, 48895, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34326. -/
noncomputable def v34326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 40 ⟨7, 48895, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34327. -/
noncomputable def v34327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 41 ⟨7, 48895, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34328. -/
noncomputable def v34328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 42 ⟨7, 48895, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34329. -/
noncomputable def v34329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 43 ⟨7, 48895, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34330. -/
noncomputable def v34330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 44 ⟨7, 48895, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34331. -/
noncomputable def v34331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 45 ⟨7, 48895, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34332. -/
noncomputable def v34332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 46 ⟨7, 48895, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34333. -/
noncomputable def v34333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 47 ⟨7, 48895, 3, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34334. -/
noncomputable def v34334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 48 ⟨7, 48895, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34335. -/
noncomputable def v34335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 49 ⟨7, 48895, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34336. -/
noncomputable def v34336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 50 ⟨7, 48895, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34337. -/
noncomputable def v34337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 51 ⟨7, 48895, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34338. -/
noncomputable def v34338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 52 ⟨7, 48895, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34339. -/
noncomputable def v34339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 53 ⟨7, 48895, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34340. -/
noncomputable def v34340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 54 ⟨7, 48895, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34341. -/
noncomputable def v34341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 55 ⟨7, 48895, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34342. -/
noncomputable def v34342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 56 ⟨7, 48895, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34343. -/
noncomputable def v34343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 57 ⟨7, 48895, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34344. -/
noncomputable def v34344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 58 ⟨7, 48895, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34345. -/
noncomputable def v34345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 59 ⟨7, 48895, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34346. -/
noncomputable def v34346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 60 ⟨7, 48895, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34347. -/
noncomputable def v34347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 61 ⟨7, 48895, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34348. -/
noncomputable def v34348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 62 ⟨7, 48895, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34349. -/
noncomputable def v34349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 63 ⟨7, 48895, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34350. -/
noncomputable def v34350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 64 ⟨7, 48895, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34351. -/
noncomputable def v34351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 65 ⟨7, 48895, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34352. -/
noncomputable def v34352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 66 ⟨7, 48895, 5, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34353. -/
noncomputable def v34353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 67 ⟨7, 48895, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34354. -/
noncomputable def v34354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 68 ⟨7, 48895, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34355. -/
noncomputable def v34355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 69 ⟨7, 48895, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34356. -/
noncomputable def v34356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 70 ⟨7, 48895, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34357. -/
noncomputable def v34357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 71 ⟨7, 48895, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34358. -/
noncomputable def v34358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 72 ⟨7, 48895, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34359. -/
noncomputable def v34359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 73 ⟨7, 48895, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34360. -/
noncomputable def v34360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 74 ⟨7, 48895, 6, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34361. -/
noncomputable def v34361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 75 ⟨7, 48895, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34362. -/
noncomputable def v34362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 76 ⟨7, 48895, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34363. -/
noncomputable def v34363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 77 ⟨7, 48895, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34364. -/
noncomputable def v34364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 78 ⟨7, 48895, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34365. -/
noncomputable def v34365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 79 ⟨7, 48895, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34366. -/
noncomputable def v34366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 80 ⟨7, 48895, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34367. -/
noncomputable def v34367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 81 ⟨7, 48895, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34368. -/
noncomputable def v34368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 82 ⟨7, 48895, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34369. -/
noncomputable def v34369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 83 ⟨7, 48895, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34370. -/
noncomputable def v34370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 84 ⟨7, 48895, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34371. -/
noncomputable def v34371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 85 ⟨7, 48895, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34372. -/
noncomputable def v34372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 86 ⟨7, 48895, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34373. -/
noncomputable def v34373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 87 ⟨7, 48895, 9, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34374. -/
noncomputable def v34374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 88 ⟨7, 48895, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34375. -/
noncomputable def v34375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 89 ⟨7, 48895, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34376. -/
noncomputable def v34376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 90 ⟨7, 48895, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34377. -/
noncomputable def v34377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 91 ⟨7, 48895, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34378. -/
noncomputable def v34378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 92 ⟨7, 48895, 10, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34379. -/
noncomputable def v34379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 93 ⟨7, 48895, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34380. -/
noncomputable def v34380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 94 ⟨7, 48895, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34381. -/
noncomputable def v34381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 95 ⟨7, 48895, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34382. -/
noncomputable def v34382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 96 ⟨7, 48895, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34383. -/
noncomputable def v34383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 97 ⟨7, 48895, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34384. -/
noncomputable def v34384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 98 ⟨7, 48895, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34385. -/
noncomputable def v34385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 99 ⟨7, 48895, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34386. -/
noncomputable def v34386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 100 ⟨7, 48895, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34387. -/
noncomputable def v34387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 101 ⟨7, 48895, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34388. -/
noncomputable def v34388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 102 ⟨7, 48895, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34389. -/
noncomputable def v34389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 103 ⟨7, 48895, 13, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34390. -/
noncomputable def v34390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48895 group7_48895_valid 104 ⟨7, 48895, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 49084. -/
noncomputable def group7Mask49084 : List PatternKey := [⟨7, 49084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 49084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    49084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084,
    2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 2, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 2, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 2, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 49084, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 49084, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 49084, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    49084, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084,
    5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 5, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 11, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 11, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 49084, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 13, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 49084, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩]
theorem group7_49084_valid : ∀ k ∈ group7Mask49084, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (49084 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 34391. -/
noncomputable def v34391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49084 group7_49084_valid 0 ⟨7, 49084, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34392. -/
noncomputable def v34392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49084 group7_49084_valid 1 ⟨7, 49084, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34393. -/
noncomputable def v34393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49084 group7_49084_valid 2 ⟨7, 49084, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34394. -/
noncomputable def v34394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49084 group7_49084_valid 3 ⟨7, 49084, 2, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34395. -/
noncomputable def v34395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49084 group7_49084_valid 4 ⟨7, 49084, 2, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34396. -/
noncomputable def v34396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49084 group7_49084_valid 5 ⟨7, 49084, 2, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34397. -/
noncomputable def v34397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49084 group7_49084_valid 6 ⟨7, 49084, 2, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34398. -/
noncomputable def v34398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49084 group7_49084_valid 7 ⟨7, 49084, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34399. -/
noncomputable def v34399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49084 group7_49084_valid 8 ⟨7, 49084, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34400. -/
noncomputable def v34400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49084 group7_49084_valid 9 ⟨7, 49084, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34401. -/
noncomputable def v34401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49084 group7_49084_valid 10 ⟨7, 49084, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34402. -/
noncomputable def v34402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49084 group7_49084_valid 11 ⟨7, 49084, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34403. -/
noncomputable def v34403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49084 group7_49084_valid 12 ⟨7, 49084, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34404. -/
noncomputable def v34404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49084 group7_49084_valid 13 ⟨7, 49084, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34405. -/
noncomputable def v34405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49084 group7_49084_valid 14 ⟨7, 49084, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34406. -/
noncomputable def v34406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49084 group7_49084_valid 15 ⟨7, 49084, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34407. -/
noncomputable def v34407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49084 group7_49084_valid 16 ⟨7, 49084, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34408. -/
noncomputable def v34408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49084 group7_49084_valid 17 ⟨7, 49084, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34409. -/
noncomputable def v34409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49084 group7_49084_valid 18 ⟨7, 49084, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34410. -/
noncomputable def v34410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49084 group7_49084_valid 19 ⟨7, 49084, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34411. -/
noncomputable def v34411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49084 group7_49084_valid 20 ⟨7, 49084, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34412. -/
noncomputable def v34412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49084 group7_49084_valid 21 ⟨7, 49084, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34413. -/
noncomputable def v34413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49084 group7_49084_valid 22 ⟨7, 49084, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34414. -/
noncomputable def v34414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49084 group7_49084_valid 23 ⟨7, 49084, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34415. -/
noncomputable def v34415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49084 group7_49084_valid 24 ⟨7, 49084, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34416. -/
noncomputable def v34416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49084 group7_49084_valid 25 ⟨7, 49084, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34417. -/
noncomputable def v34417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49084 group7_49084_valid 26 ⟨7, 49084, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34418. -/
noncomputable def v34418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49084 group7_49084_valid 27 ⟨7, 49084, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34419. -/
noncomputable def v34419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49084 group7_49084_valid 28 ⟨7, 49084, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34420. -/
noncomputable def v34420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49084 group7_49084_valid 29 ⟨7, 49084, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34421. -/
noncomputable def v34421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49084 group7_49084_valid 30 ⟨7, 49084, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 49085. -/
noncomputable def group7Mask49085 : List PatternKey := [⟨7, 49085, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 49085, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    49085, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085,
    0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 2, 2,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 2, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 49085, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 49085, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 49085, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    49085, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085,
    2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 4, 5,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 4, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 49085, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 49085, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 49085, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 49085, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    49085, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    49085, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    49085, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    49085, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_49085_valid : ∀ k ∈ group7Mask49085, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (49085 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 34422. -/
noncomputable def v34422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 0 ⟨7, 49085, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34423. -/
noncomputable def v34423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 1 ⟨7, 49085, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34424. -/
noncomputable def v34424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 2 ⟨7, 49085, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34425. -/
noncomputable def v34425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 3 ⟨7, 49085, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34426. -/
noncomputable def v34426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 4 ⟨7, 49085, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34427. -/
noncomputable def v34427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 5 ⟨7, 49085, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34428. -/
noncomputable def v34428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 6 ⟨7, 49085, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34429. -/
noncomputable def v34429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 7 ⟨7, 49085, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34430. -/
noncomputable def v34430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 8 ⟨7, 49085, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34431. -/
noncomputable def v34431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 9 ⟨7, 49085, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34432. -/
noncomputable def v34432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 10 ⟨7, 49085, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34433. -/
noncomputable def v34433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 11 ⟨7, 49085, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34434. -/
noncomputable def v34434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 12 ⟨7, 49085, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34435. -/
noncomputable def v34435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 13 ⟨7, 49085, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34436. -/
noncomputable def v34436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 14 ⟨7, 49085, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34437. -/
noncomputable def v34437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 15 ⟨7, 49085, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34438. -/
noncomputable def v34438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 16 ⟨7, 49085, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34439. -/
noncomputable def v34439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 17 ⟨7, 49085, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34440. -/
noncomputable def v34440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 18 ⟨7, 49085, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34441. -/
noncomputable def v34441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 19 ⟨7, 49085, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34442. -/
noncomputable def v34442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 20 ⟨7, 49085, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34443. -/
noncomputable def v34443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 21 ⟨7, 49085, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34444. -/
noncomputable def v34444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 22 ⟨7, 49085, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34445. -/
noncomputable def v34445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 23 ⟨7, 49085, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34446. -/
noncomputable def v34446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 24 ⟨7, 49085, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34447. -/
noncomputable def v34447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 25 ⟨7, 49085, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34448. -/
noncomputable def v34448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 26 ⟨7, 49085, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34449. -/
noncomputable def v34449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 27 ⟨7, 49085, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34450. -/
noncomputable def v34450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 28 ⟨7, 49085, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34451. -/
noncomputable def v34451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 29 ⟨7, 49085, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34452. -/
noncomputable def v34452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 30 ⟨7, 49085, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34453. -/
noncomputable def v34453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 31 ⟨7, 49085, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34454. -/
noncomputable def v34454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 32 ⟨7, 49085, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34455. -/
noncomputable def v34455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 33 ⟨7, 49085, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34456. -/
noncomputable def v34456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 34 ⟨7, 49085, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34457. -/
noncomputable def v34457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 35 ⟨7, 49085, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34458. -/
noncomputable def v34458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 36 ⟨7, 49085, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34459. -/
noncomputable def v34459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49085 group7_49085_valid 37 ⟨7, 49085, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
end EN.Certificate.SharedKeys
