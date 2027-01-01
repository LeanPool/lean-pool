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

/-! Certify the serialized canonical keys of the patterns used in the replay. -/


@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The canonical keys on 7 active vertices and adjacency mask 44407. -/
noncomputable def group7Mask44407 : List PatternKey := [⟨7, 44407, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44407, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44407, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407,
    0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 0, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 0, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 1, 1, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 44407, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44407, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44407, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407,
    1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 1, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 2, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44407, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44407, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 44407, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44407, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407,
    4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 4, 8, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 4, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44407, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44407, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 5, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44407, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44407, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407,
    5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 6, 8,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 6, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 6, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 44407, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44407, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 8, 13, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44407, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44407, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44407, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44407, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44407, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44407, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_44407_valid : ∀ k ∈ group7Mask44407, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44407 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 27868. -/
noncomputable def v27868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 0 ⟨7, 44407, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27869. -/
noncomputable def v27869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 1 ⟨7, 44407, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27870. -/
noncomputable def v27870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 2 ⟨7, 44407, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27871. -/
noncomputable def v27871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 3 ⟨7, 44407, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27872. -/
noncomputable def v27872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 4 ⟨7, 44407, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27873. -/
noncomputable def v27873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 5 ⟨7, 44407, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27874. -/
noncomputable def v27874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 6 ⟨7, 44407, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27875. -/
noncomputable def v27875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 7 ⟨7, 44407, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27876. -/
noncomputable def v27876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 8 ⟨7, 44407, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27877. -/
noncomputable def v27877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 9 ⟨7, 44407, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27878. -/
noncomputable def v27878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 10 ⟨7, 44407, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27879. -/
noncomputable def v27879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 11 ⟨7, 44407, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27880. -/
noncomputable def v27880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 12 ⟨7, 44407, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27881. -/
noncomputable def v27881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 13 ⟨7, 44407, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27882. -/
noncomputable def v27882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 14 ⟨7, 44407, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27883. -/
noncomputable def v27883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 15 ⟨7, 44407, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27884. -/
noncomputable def v27884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 16 ⟨7, 44407, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27885. -/
noncomputable def v27885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 17 ⟨7, 44407, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27886. -/
noncomputable def v27886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 18 ⟨7, 44407, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27887. -/
noncomputable def v27887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 19 ⟨7, 44407, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27888. -/
noncomputable def v27888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 20 ⟨7, 44407, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27889. -/
noncomputable def v27889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 21 ⟨7, 44407, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27890. -/
noncomputable def v27890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 22 ⟨7, 44407, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27891. -/
noncomputable def v27891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 23 ⟨7, 44407, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27892. -/
noncomputable def v27892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 24 ⟨7, 44407, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27893. -/
noncomputable def v27893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 25 ⟨7, 44407, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27894. -/
noncomputable def v27894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 26 ⟨7, 44407, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27895. -/
noncomputable def v27895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 27 ⟨7, 44407, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27896. -/
noncomputable def v27896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 28 ⟨7, 44407, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27897. -/
noncomputable def v27897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 29 ⟨7, 44407, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27898. -/
noncomputable def v27898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 30 ⟨7, 44407, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27899. -/
noncomputable def v27899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 31 ⟨7, 44407, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27900. -/
noncomputable def v27900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 32 ⟨7, 44407, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27901. -/
noncomputable def v27901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 33 ⟨7, 44407, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27902. -/
noncomputable def v27902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 34 ⟨7, 44407, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27903. -/
noncomputable def v27903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 35 ⟨7, 44407, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27904. -/
noncomputable def v27904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 36 ⟨7, 44407, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27905. -/
noncomputable def v27905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 37 ⟨7, 44407, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27906. -/
noncomputable def v27906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 38 ⟨7, 44407, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27907. -/
noncomputable def v27907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 39 ⟨7, 44407, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27908. -/
noncomputable def v27908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 40 ⟨7, 44407, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27909. -/
noncomputable def v27909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 41 ⟨7, 44407, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27910. -/
noncomputable def v27910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 42 ⟨7, 44407, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27911. -/
noncomputable def v27911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 43 ⟨7, 44407, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27912. -/
noncomputable def v27912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 44 ⟨7, 44407, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27913. -/
noncomputable def v27913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 45 ⟨7, 44407, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27914. -/
noncomputable def v27914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 46 ⟨7, 44407, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27915. -/
noncomputable def v27915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 47 ⟨7, 44407, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27916. -/
noncomputable def v27916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 48 ⟨7, 44407, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27917. -/
noncomputable def v27917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 49 ⟨7, 44407, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27918. -/
noncomputable def v27918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 50 ⟨7, 44407, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27919. -/
noncomputable def v27919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 51 ⟨7, 44407, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27920. -/
noncomputable def v27920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 52 ⟨7, 44407, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27921. -/
noncomputable def v27921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 53 ⟨7, 44407, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27922. -/
noncomputable def v27922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 54 ⟨7, 44407, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27923. -/
noncomputable def v27923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 55 ⟨7, 44407, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27924. -/
noncomputable def v27924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 56 ⟨7, 44407, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27925. -/
noncomputable def v27925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 57 ⟨7, 44407, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27926. -/
noncomputable def v27926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 58 ⟨7, 44407, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27927. -/
noncomputable def v27927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 59 ⟨7, 44407, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27928. -/
noncomputable def v27928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 60 ⟨7, 44407, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27929. -/
noncomputable def v27929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 61 ⟨7, 44407, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27930. -/
noncomputable def v27930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 62 ⟨7, 44407, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27931. -/
noncomputable def v27931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 63 ⟨7, 44407, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27932. -/
noncomputable def v27932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 64 ⟨7, 44407, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27933. -/
noncomputable def v27933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44407 group7_44407_valid 65 ⟨7, 44407, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44412. -/
noncomputable def group7Mask44412 : List PatternKey := [⟨7, 44412, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44412, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44412, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44412, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44412, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44412,
    2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44412, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44412, 2, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44412, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44412, 2, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44412, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44412, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44412, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44412, 4, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44412, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44412, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44412, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44412, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44412,
    6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44412, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44412, 6, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44412, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44412, 8, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44412, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44412, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44412, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44412, 8, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44412, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44412, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 44412, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44412, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_44412_valid : ∀ k ∈ group7Mask44412, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44412 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 27934. -/
noncomputable def v27934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44412 group7_44412_valid 0 ⟨7, 44412, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27935. -/
noncomputable def v27935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44412 group7_44412_valid 1 ⟨7, 44412, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27936. -/
noncomputable def v27936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44412 group7_44412_valid 2 ⟨7, 44412, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27937. -/
noncomputable def v27937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44412 group7_44412_valid 3 ⟨7, 44412, 2, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27938. -/
noncomputable def v27938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44412 group7_44412_valid 4 ⟨7, 44412, 2, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27939. -/
noncomputable def v27939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44412 group7_44412_valid 5 ⟨7, 44412, 2, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27940. -/
noncomputable def v27940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44412 group7_44412_valid 6 ⟨7, 44412, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27941. -/
noncomputable def v27941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44412 group7_44412_valid 7 ⟨7, 44412, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27942. -/
noncomputable def v27942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44412 group7_44412_valid 8 ⟨7, 44412, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27943. -/
noncomputable def v27943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44412 group7_44412_valid 9 ⟨7, 44412, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27944. -/
noncomputable def v27944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44412 group7_44412_valid 10 ⟨7, 44412, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27945. -/
noncomputable def v27945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44412 group7_44412_valid 11 ⟨7, 44412, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27946. -/
noncomputable def v27946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44412 group7_44412_valid 12 ⟨7, 44412, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27947. -/
noncomputable def v27947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44412 group7_44412_valid 13 ⟨7, 44412, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27948. -/
noncomputable def v27948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44412 group7_44412_valid 14 ⟨7, 44412, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27949. -/
noncomputable def v27949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44412 group7_44412_valid 15 ⟨7, 44412, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27950. -/
noncomputable def v27950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44412 group7_44412_valid 16 ⟨7, 44412, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27951. -/
noncomputable def v27951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44412 group7_44412_valid 17 ⟨7, 44412, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27952. -/
noncomputable def v27952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44412 group7_44412_valid 18 ⟨7, 44412, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27953. -/
noncomputable def v27953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44412 group7_44412_valid 19 ⟨7, 44412, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27954. -/
noncomputable def v27954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44412 group7_44412_valid 20 ⟨7, 44412, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27955. -/
noncomputable def v27955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44412 group7_44412_valid 21 ⟨7, 44412, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27956. -/
noncomputable def v27956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44412 group7_44412_valid 22 ⟨7, 44412, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27957. -/
noncomputable def v27957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44412 group7_44412_valid 23 ⟨7, 44412, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27958. -/
noncomputable def v27958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44412 group7_44412_valid 24 ⟨7, 44412, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27959. -/
noncomputable def v27959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44412 group7_44412_valid 25 ⟨7, 44412, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27960. -/
noncomputable def v27960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44412 group7_44412_valid 26 ⟨7, 44412, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27961. -/
noncomputable def v27961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44412 group7_44412_valid 27 ⟨7, 44412, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27962. -/
noncomputable def v27962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44412 group7_44412_valid 28 ⟨7, 44412, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27963. -/
noncomputable def v27963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44412 group7_44412_valid 29 ⟨7, 44412, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27964. -/
noncomputable def v27964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44412 group7_44412_valid 30 ⟨7, 44412, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44413. -/
noncomputable def group7Mask44413 : List PatternKey := [⟨7, 44413, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44413, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44413, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413,
    0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 0, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 0, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 2, 2, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 44413, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44413, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44413, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413,
    2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 2, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 3, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44413, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44413, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 44413, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44413, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413,
    4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 4, 8, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 4, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44413, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44413, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 5, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44413, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44413, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413,
    5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 6, 8,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 6, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 6, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 44413, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44413, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 8, 13, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44413, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44413, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44413, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44413, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44413, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44413, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_44413_valid : ∀ k ∈ group7Mask44413, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44413 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 27965. -/
noncomputable def v27965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 0 ⟨7, 44413, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27966. -/
noncomputable def v27966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 1 ⟨7, 44413, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27967. -/
noncomputable def v27967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 2 ⟨7, 44413, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27968. -/
noncomputable def v27968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 3 ⟨7, 44413, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27969. -/
noncomputable def v27969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 4 ⟨7, 44413, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27970. -/
noncomputable def v27970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 5 ⟨7, 44413, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27971. -/
noncomputable def v27971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 6 ⟨7, 44413, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27972. -/
noncomputable def v27972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 7 ⟨7, 44413, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27973. -/
noncomputable def v27973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 8 ⟨7, 44413, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27974. -/
noncomputable def v27974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 9 ⟨7, 44413, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27975. -/
noncomputable def v27975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 10 ⟨7, 44413, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27976. -/
noncomputable def v27976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 11 ⟨7, 44413, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27977. -/
noncomputable def v27977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 12 ⟨7, 44413, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27978. -/
noncomputable def v27978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 13 ⟨7, 44413, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27979. -/
noncomputable def v27979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 14 ⟨7, 44413, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27980. -/
noncomputable def v27980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 15 ⟨7, 44413, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27981. -/
noncomputable def v27981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 16 ⟨7, 44413, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27982. -/
noncomputable def v27982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 17 ⟨7, 44413, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27983. -/
noncomputable def v27983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 18 ⟨7, 44413, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27984. -/
noncomputable def v27984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 19 ⟨7, 44413, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27985. -/
noncomputable def v27985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 20 ⟨7, 44413, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27986. -/
noncomputable def v27986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 21 ⟨7, 44413, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27987. -/
noncomputable def v27987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 22 ⟨7, 44413, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27988. -/
noncomputable def v27988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 23 ⟨7, 44413, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27989. -/
noncomputable def v27989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 24 ⟨7, 44413, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27990. -/
noncomputable def v27990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 25 ⟨7, 44413, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27991. -/
noncomputable def v27991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 26 ⟨7, 44413, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27992. -/
noncomputable def v27992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 27 ⟨7, 44413, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27993. -/
noncomputable def v27993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 28 ⟨7, 44413, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27994. -/
noncomputable def v27994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 29 ⟨7, 44413, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27995. -/
noncomputable def v27995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 30 ⟨7, 44413, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27996. -/
noncomputable def v27996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 31 ⟨7, 44413, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27997. -/
noncomputable def v27997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 32 ⟨7, 44413, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27998. -/
noncomputable def v27998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 33 ⟨7, 44413, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 27999. -/
noncomputable def v27999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 34 ⟨7, 44413, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28000. -/
noncomputable def v28000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 35 ⟨7, 44413, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28001. -/
noncomputable def v28001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 36 ⟨7, 44413, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28002. -/
noncomputable def v28002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 37 ⟨7, 44413, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28003. -/
noncomputable def v28003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 38 ⟨7, 44413, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28004. -/
noncomputable def v28004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 39 ⟨7, 44413, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28005. -/
noncomputable def v28005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 40 ⟨7, 44413, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28006. -/
noncomputable def v28006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 41 ⟨7, 44413, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28007. -/
noncomputable def v28007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 42 ⟨7, 44413, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28008. -/
noncomputable def v28008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 43 ⟨7, 44413, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28009. -/
noncomputable def v28009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 44 ⟨7, 44413, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28010. -/
noncomputable def v28010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 45 ⟨7, 44413, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28011. -/
noncomputable def v28011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 46 ⟨7, 44413, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28012. -/
noncomputable def v28012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 47 ⟨7, 44413, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28013. -/
noncomputable def v28013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 48 ⟨7, 44413, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28014. -/
noncomputable def v28014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 49 ⟨7, 44413, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28015. -/
noncomputable def v28015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 50 ⟨7, 44413, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28016. -/
noncomputable def v28016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 51 ⟨7, 44413, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28017. -/
noncomputable def v28017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 52 ⟨7, 44413, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28018. -/
noncomputable def v28018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 53 ⟨7, 44413, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28019. -/
noncomputable def v28019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 54 ⟨7, 44413, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28020. -/
noncomputable def v28020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 55 ⟨7, 44413, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28021. -/
noncomputable def v28021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 56 ⟨7, 44413, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28022. -/
noncomputable def v28022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 57 ⟨7, 44413, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28023. -/
noncomputable def v28023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 58 ⟨7, 44413, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28024. -/
noncomputable def v28024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 59 ⟨7, 44413, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28025. -/
noncomputable def v28025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 60 ⟨7, 44413, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28026. -/
noncomputable def v28026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 61 ⟨7, 44413, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28027. -/
noncomputable def v28027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 62 ⟨7, 44413, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28028. -/
noncomputable def v28028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 63 ⟨7, 44413, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28029. -/
noncomputable def v28029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 64 ⟨7, 44413, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28030. -/
noncomputable def v28030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44413 group7_44413_valid 65 ⟨7, 44413, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44415. -/
noncomputable def group7Mask44415 : List PatternKey := [⟨7, 44415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44415, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44415, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415,
    0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 0, 8, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 0, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44415, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44415, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44415, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44415, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415,
    2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 2, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 4, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44415, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44415, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 44415, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44415, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415,
    6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 6, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 8, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44415, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44415, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 10, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44415, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 44415, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_44415_valid : ∀ k ∈ group7Mask44415, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44415 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 28031. -/
noncomputable def v28031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 0 ⟨7, 44415, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28032. -/
noncomputable def v28032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 1 ⟨7, 44415, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28033. -/
noncomputable def v28033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 2 ⟨7, 44415, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28034. -/
noncomputable def v28034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 3 ⟨7, 44415, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28035. -/
noncomputable def v28035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 4 ⟨7, 44415, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28036. -/
noncomputable def v28036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 5 ⟨7, 44415, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28037. -/
noncomputable def v28037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 6 ⟨7, 44415, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28038. -/
noncomputable def v28038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 7 ⟨7, 44415, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28039. -/
noncomputable def v28039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 8 ⟨7, 44415, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28040. -/
noncomputable def v28040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 9 ⟨7, 44415, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28041. -/
noncomputable def v28041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 10 ⟨7, 44415, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28042. -/
noncomputable def v28042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 11 ⟨7, 44415, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28043. -/
noncomputable def v28043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 12 ⟨7, 44415, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28044. -/
noncomputable def v28044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 13 ⟨7, 44415, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28045. -/
noncomputable def v28045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 14 ⟨7, 44415, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28046. -/
noncomputable def v28046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 15 ⟨7, 44415, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28047. -/
noncomputable def v28047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 16 ⟨7, 44415, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28048. -/
noncomputable def v28048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 17 ⟨7, 44415, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28049. -/
noncomputable def v28049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 18 ⟨7, 44415, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28050. -/
noncomputable def v28050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 19 ⟨7, 44415, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28051. -/
noncomputable def v28051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 20 ⟨7, 44415, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28052. -/
noncomputable def v28052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 21 ⟨7, 44415, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28053. -/
noncomputable def v28053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 22 ⟨7, 44415, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28054. -/
noncomputable def v28054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 23 ⟨7, 44415, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28055. -/
noncomputable def v28055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 24 ⟨7, 44415, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28056. -/
noncomputable def v28056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 25 ⟨7, 44415, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28057. -/
noncomputable def v28057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 26 ⟨7, 44415, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28058. -/
noncomputable def v28058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 27 ⟨7, 44415, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28059. -/
noncomputable def v28059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 28 ⟨7, 44415, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28060. -/
noncomputable def v28060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 29 ⟨7, 44415, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28061. -/
noncomputable def v28061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 30 ⟨7, 44415, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28062. -/
noncomputable def v28062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 31 ⟨7, 44415, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28063. -/
noncomputable def v28063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 32 ⟨7, 44415, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28064. -/
noncomputable def v28064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 33 ⟨7, 44415, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28065. -/
noncomputable def v28065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 34 ⟨7, 44415, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28066. -/
noncomputable def v28066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 35 ⟨7, 44415, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28067. -/
noncomputable def v28067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 36 ⟨7, 44415, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28068. -/
noncomputable def v28068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 37 ⟨7, 44415, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28069. -/
noncomputable def v28069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 38 ⟨7, 44415, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28070. -/
noncomputable def v28070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 39 ⟨7, 44415, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28071. -/
noncomputable def v28071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 40 ⟨7, 44415, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28072. -/
noncomputable def v28072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 41 ⟨7, 44415, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28073. -/
noncomputable def v28073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44415 group7_44415_valid 42 ⟨7, 44415, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44460. -/
noncomputable def group7Mask44460 : List PatternKey := [⟨7, 44460, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44460, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44460, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44460, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44460, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44460,
    2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44460, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44460, 2, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44460, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44460, 3, 3, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44460, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44460, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44460, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44460, 3, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44460, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44460, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44460, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44460, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44460,
    5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44460, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44460, 5, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44460, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44460, 11, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44460, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44460, 13, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44460, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44460, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩]
theorem group7_44460_valid : ∀ k ∈ group7Mask44460, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44460 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 28074. -/
noncomputable def v28074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44460 group7_44460_valid 0 ⟨7, 44460, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28075. -/
noncomputable def v28075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44460 group7_44460_valid 1 ⟨7, 44460, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28076. -/
noncomputable def v28076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44460 group7_44460_valid 2 ⟨7, 44460, 2, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28077. -/
noncomputable def v28077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44460 group7_44460_valid 3 ⟨7, 44460, 2, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28078. -/
noncomputable def v28078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44460 group7_44460_valid 4 ⟨7, 44460, 2, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28079. -/
noncomputable def v28079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44460 group7_44460_valid 5 ⟨7, 44460, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28080. -/
noncomputable def v28080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44460 group7_44460_valid 6 ⟨7, 44460, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28081. -/
noncomputable def v28081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44460 group7_44460_valid 7 ⟨7, 44460, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28082. -/
noncomputable def v28082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44460 group7_44460_valid 8 ⟨7, 44460, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28083. -/
noncomputable def v28083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44460 group7_44460_valid 9 ⟨7, 44460, 3, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28084. -/
noncomputable def v28084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44460 group7_44460_valid 10 ⟨7, 44460, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28085. -/
noncomputable def v28085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44460 group7_44460_valid 11 ⟨7, 44460, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28086. -/
noncomputable def v28086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44460 group7_44460_valid 12 ⟨7, 44460, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28087. -/
noncomputable def v28087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44460 group7_44460_valid 13 ⟨7, 44460, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28088. -/
noncomputable def v28088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44460 group7_44460_valid 14 ⟨7, 44460, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28089. -/
noncomputable def v28089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44460 group7_44460_valid 15 ⟨7, 44460, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28090. -/
noncomputable def v28090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44460 group7_44460_valid 16 ⟨7, 44460, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28091. -/
noncomputable def v28091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44460 group7_44460_valid 17 ⟨7, 44460, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28092. -/
noncomputable def v28092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44460 group7_44460_valid 18 ⟨7, 44460, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28093. -/
noncomputable def v28093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44460 group7_44460_valid 19 ⟨7, 44460, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28094. -/
noncomputable def v28094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44460 group7_44460_valid 20 ⟨7, 44460, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28095. -/
noncomputable def v28095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44460 group7_44460_valid 21 ⟨7, 44460, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28096. -/
noncomputable def v28096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44460 group7_44460_valid 22 ⟨7, 44460, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28097. -/
noncomputable def v28097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44460 group7_44460_valid 23 ⟨7, 44460, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28098. -/
noncomputable def v28098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44460 group7_44460_valid 24 ⟨7, 44460, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28099. -/
noncomputable def v28099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44460 group7_44460_valid 25 ⟨7, 44460, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28100. -/
noncomputable def v28100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44460 group7_44460_valid 26 ⟨7, 44460, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44461. -/
noncomputable def group7Mask44461 : List PatternKey := [⟨7, 44461, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44461, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44461, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461,
    0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 2, 2,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 2, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44461, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44461, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 2, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44461, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44461, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461,
    3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 3, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 3, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 5, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 44461, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44461, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 11, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44461, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44461, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44461, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_44461_valid : ∀ k ∈ group7Mask44461, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44461 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 28101. -/
noncomputable def v28101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 0 ⟨7, 44461, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28102. -/
noncomputable def v28102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 1 ⟨7, 44461, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28103. -/
noncomputable def v28103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 2 ⟨7, 44461, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28104. -/
noncomputable def v28104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 3 ⟨7, 44461, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28105. -/
noncomputable def v28105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 4 ⟨7, 44461, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28106. -/
noncomputable def v28106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 5 ⟨7, 44461, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28107. -/
noncomputable def v28107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 6 ⟨7, 44461, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28108. -/
noncomputable def v28108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 7 ⟨7, 44461, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28109. -/
noncomputable def v28109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 8 ⟨7, 44461, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28110. -/
noncomputable def v28110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 9 ⟨7, 44461, 2, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28111. -/
noncomputable def v28111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 10 ⟨7, 44461, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28112. -/
noncomputable def v28112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 11 ⟨7, 44461, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28113. -/
noncomputable def v28113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 12 ⟨7, 44461, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28114. -/
noncomputable def v28114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 13 ⟨7, 44461, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28115. -/
noncomputable def v28115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 14 ⟨7, 44461, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28116. -/
noncomputable def v28116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 15 ⟨7, 44461, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28117. -/
noncomputable def v28117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 16 ⟨7, 44461, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28118. -/
noncomputable def v28118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 17 ⟨7, 44461, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28119. -/
noncomputable def v28119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 18 ⟨7, 44461, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28120. -/
noncomputable def v28120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 19 ⟨7, 44461, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28121. -/
noncomputable def v28121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 20 ⟨7, 44461, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28122. -/
noncomputable def v28122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 21 ⟨7, 44461, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28123. -/
noncomputable def v28123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 22 ⟨7, 44461, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28124. -/
noncomputable def v28124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 23 ⟨7, 44461, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28125. -/
noncomputable def v28125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 24 ⟨7, 44461, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28126. -/
noncomputable def v28126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 25 ⟨7, 44461, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28127. -/
noncomputable def v28127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 26 ⟨7, 44461, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28128. -/
noncomputable def v28128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 27 ⟨7, 44461, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28129. -/
noncomputable def v28129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 28 ⟨7, 44461, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28130. -/
noncomputable def v28130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 29 ⟨7, 44461, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28131. -/
noncomputable def v28131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 30 ⟨7, 44461, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28132. -/
noncomputable def v28132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 31 ⟨7, 44461, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28133. -/
noncomputable def v28133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 32 ⟨7, 44461, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28134. -/
noncomputable def v28134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44461 group7_44461_valid 33 ⟨7, 44461, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44462. -/
noncomputable def group7Mask44462 : List PatternKey := [⟨7, 44462, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44462, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44462, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462,
    1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 1, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 1, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44462, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 2, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44462, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44462, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462,
    2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 3, 5,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 3, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44462, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44462, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 3, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44462, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44462, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462,
    5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 5, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 7, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44462, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 7, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44462, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 7, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44462, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44462, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44462, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44462, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44462, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44462, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44462, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44462, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_44462_valid : ∀ k ∈ group7Mask44462, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44462 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 28135. -/
noncomputable def v28135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 0 ⟨7, 44462, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28136. -/
noncomputable def v28136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 1 ⟨7, 44462, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28137. -/
noncomputable def v28137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 2 ⟨7, 44462, 1, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28138. -/
noncomputable def v28138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 3 ⟨7, 44462, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28139. -/
noncomputable def v28139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 4 ⟨7, 44462, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28140. -/
noncomputable def v28140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 5 ⟨7, 44462, 1, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28141. -/
noncomputable def v28141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 6 ⟨7, 44462, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28142. -/
noncomputable def v28142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 7 ⟨7, 44462, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28143. -/
noncomputable def v28143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 8 ⟨7, 44462, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28144. -/
noncomputable def v28144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 9 ⟨7, 44462, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28145. -/
noncomputable def v28145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 10 ⟨7, 44462, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28146. -/
noncomputable def v28146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 11 ⟨7, 44462, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28147. -/
noncomputable def v28147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 12 ⟨7, 44462, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28148. -/
noncomputable def v28148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 13 ⟨7, 44462, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28149. -/
noncomputable def v28149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 14 ⟨7, 44462, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28150. -/
noncomputable def v28150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 15 ⟨7, 44462, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28151. -/
noncomputable def v28151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 16 ⟨7, 44462, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28152. -/
noncomputable def v28152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 17 ⟨7, 44462, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28153. -/
noncomputable def v28153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 18 ⟨7, 44462, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28154. -/
noncomputable def v28154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 19 ⟨7, 44462, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28155. -/
noncomputable def v28155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 20 ⟨7, 44462, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28156. -/
noncomputable def v28156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 21 ⟨7, 44462, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28157. -/
noncomputable def v28157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 22 ⟨7, 44462, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28158. -/
noncomputable def v28158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 23 ⟨7, 44462, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28159. -/
noncomputable def v28159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 24 ⟨7, 44462, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28160. -/
noncomputable def v28160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 25 ⟨7, 44462, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28161. -/
noncomputable def v28161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 26 ⟨7, 44462, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28162. -/
noncomputable def v28162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 27 ⟨7, 44462, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28163. -/
noncomputable def v28163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 28 ⟨7, 44462, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28164. -/
noncomputable def v28164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 29 ⟨7, 44462, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28165. -/
noncomputable def v28165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 30 ⟨7, 44462, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28166. -/
noncomputable def v28166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 31 ⟨7, 44462, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28167. -/
noncomputable def v28167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 32 ⟨7, 44462, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28168. -/
noncomputable def v28168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 33 ⟨7, 44462, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28169. -/
noncomputable def v28169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 34 ⟨7, 44462, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28170. -/
noncomputable def v28170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 35 ⟨7, 44462, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28171. -/
noncomputable def v28171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 36 ⟨7, 44462, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28172. -/
noncomputable def v28172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 37 ⟨7, 44462, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28173. -/
noncomputable def v28173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 38 ⟨7, 44462, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28174. -/
noncomputable def v28174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 39 ⟨7, 44462, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28175. -/
noncomputable def v28175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 40 ⟨7, 44462, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28176. -/
noncomputable def v28176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 41 ⟨7, 44462, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28177. -/
noncomputable def v28177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 42 ⟨7, 44462, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28178. -/
noncomputable def v28178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 43 ⟨7, 44462, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28179. -/
noncomputable def v28179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 44 ⟨7, 44462, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28180. -/
noncomputable def v28180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 45 ⟨7, 44462, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28181. -/
noncomputable def v28181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 46 ⟨7, 44462, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28182. -/
noncomputable def v28182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 47 ⟨7, 44462, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28183. -/
noncomputable def v28183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 48 ⟨7, 44462, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28184. -/
noncomputable def v28184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 49 ⟨7, 44462, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28185. -/
noncomputable def v28185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 50 ⟨7, 44462, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28186. -/
noncomputable def v28186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 51 ⟨7, 44462, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28187. -/
noncomputable def v28187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 52 ⟨7, 44462, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28188. -/
noncomputable def v28188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 53 ⟨7, 44462, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28189. -/
noncomputable def v28189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44462 group7_44462_valid 54 ⟨7, 44462, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44463. -/
noncomputable def group7Mask44463 : List PatternKey := [⟨7, 44463, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44463, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44463, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463,
    0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 0, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 0, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 1, 1, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 44463, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 1, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44463, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44463, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463,
    1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 1, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 2, 3, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44463, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44463, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 44463, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44463, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463,
    3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 3, 8, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 3, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44463, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44463, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 5, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44463, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44463, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463,
    5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 7, 8,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 7, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 7, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 44463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44463, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 8, 13, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44463, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44463, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44463, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44463, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44463, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44463, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_44463_valid : ∀ k ∈ group7Mask44463, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44463 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 28190. -/
noncomputable def v28190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 0 ⟨7, 44463, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28191. -/
noncomputable def v28191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 1 ⟨7, 44463, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28192. -/
noncomputable def v28192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 2 ⟨7, 44463, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28193. -/
noncomputable def v28193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 3 ⟨7, 44463, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28194. -/
noncomputable def v28194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 4 ⟨7, 44463, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28195. -/
noncomputable def v28195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 5 ⟨7, 44463, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28196. -/
noncomputable def v28196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 6 ⟨7, 44463, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28197. -/
noncomputable def v28197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 7 ⟨7, 44463, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28198. -/
noncomputable def v28198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 8 ⟨7, 44463, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28199. -/
noncomputable def v28199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 9 ⟨7, 44463, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28200. -/
noncomputable def v28200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 10 ⟨7, 44463, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28201. -/
noncomputable def v28201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 11 ⟨7, 44463, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28202. -/
noncomputable def v28202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 12 ⟨7, 44463, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28203. -/
noncomputable def v28203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 13 ⟨7, 44463, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28204. -/
noncomputable def v28204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 14 ⟨7, 44463, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28205. -/
noncomputable def v28205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 15 ⟨7, 44463, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28206. -/
noncomputable def v28206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 16 ⟨7, 44463, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28207. -/
noncomputable def v28207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 17 ⟨7, 44463, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28208. -/
noncomputable def v28208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 18 ⟨7, 44463, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28209. -/
noncomputable def v28209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 19 ⟨7, 44463, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28210. -/
noncomputable def v28210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 20 ⟨7, 44463, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28211. -/
noncomputable def v28211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 21 ⟨7, 44463, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28212. -/
noncomputable def v28212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 22 ⟨7, 44463, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28213. -/
noncomputable def v28213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 23 ⟨7, 44463, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28214. -/
noncomputable def v28214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 24 ⟨7, 44463, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28215. -/
noncomputable def v28215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 25 ⟨7, 44463, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28216. -/
noncomputable def v28216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 26 ⟨7, 44463, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28217. -/
noncomputable def v28217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 27 ⟨7, 44463, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28218. -/
noncomputable def v28218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 28 ⟨7, 44463, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28219. -/
noncomputable def v28219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 29 ⟨7, 44463, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28220. -/
noncomputable def v28220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 30 ⟨7, 44463, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28221. -/
noncomputable def v28221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 31 ⟨7, 44463, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28222. -/
noncomputable def v28222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 32 ⟨7, 44463, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28223. -/
noncomputable def v28223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 33 ⟨7, 44463, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28224. -/
noncomputable def v28224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 34 ⟨7, 44463, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28225. -/
noncomputable def v28225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 35 ⟨7, 44463, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28226. -/
noncomputable def v28226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 36 ⟨7, 44463, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28227. -/
noncomputable def v28227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 37 ⟨7, 44463, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28228. -/
noncomputable def v28228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 38 ⟨7, 44463, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28229. -/
noncomputable def v28229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 39 ⟨7, 44463, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28230. -/
noncomputable def v28230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 40 ⟨7, 44463, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28231. -/
noncomputable def v28231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 41 ⟨7, 44463, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28232. -/
noncomputable def v28232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 42 ⟨7, 44463, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28233. -/
noncomputable def v28233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 43 ⟨7, 44463, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28234. -/
noncomputable def v28234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 44 ⟨7, 44463, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28235. -/
noncomputable def v28235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 45 ⟨7, 44463, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28236. -/
noncomputable def v28236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 46 ⟨7, 44463, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28237. -/
noncomputable def v28237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 47 ⟨7, 44463, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28238. -/
noncomputable def v28238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 48 ⟨7, 44463, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28239. -/
noncomputable def v28239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 49 ⟨7, 44463, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28240. -/
noncomputable def v28240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 50 ⟨7, 44463, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28241. -/
noncomputable def v28241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 51 ⟨7, 44463, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28242. -/
noncomputable def v28242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 52 ⟨7, 44463, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28243. -/
noncomputable def v28243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 53 ⟨7, 44463, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28244. -/
noncomputable def v28244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 54 ⟨7, 44463, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28245. -/
noncomputable def v28245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 55 ⟨7, 44463, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28246. -/
noncomputable def v28246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 56 ⟨7, 44463, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28247. -/
noncomputable def v28247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 57 ⟨7, 44463, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28248. -/
noncomputable def v28248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 58 ⟨7, 44463, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28249. -/
noncomputable def v28249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 59 ⟨7, 44463, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28250. -/
noncomputable def v28250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 60 ⟨7, 44463, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28251. -/
noncomputable def v28251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 61 ⟨7, 44463, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28252. -/
noncomputable def v28252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 62 ⟨7, 44463, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28253. -/
noncomputable def v28253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 63 ⟨7, 44463, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28254. -/
noncomputable def v28254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 64 ⟨7, 44463, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28255. -/
noncomputable def v28255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44463 group7_44463_valid 65 ⟨7, 44463, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44466. -/
noncomputable def group7Mask44466 : List PatternKey := [⟨7, 44466, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44466, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44466, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44466, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44466, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44466,
    1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44466, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44466, 1, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44466, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44466, 4, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44466, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44466, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44466, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44466, 4, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44466, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44466, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44466, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44466, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44466,
    5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44466, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44466, 5, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44466, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44466, 11, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44466, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44466, 13, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩]
theorem group7_44466_valid : ∀ k ∈ group7Mask44466, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44466 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 28256. -/
noncomputable def v28256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44466 group7_44466_valid 0 ⟨7, 44466, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28257. -/
noncomputable def v28257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44466 group7_44466_valid 1 ⟨7, 44466, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28258. -/
noncomputable def v28258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44466 group7_44466_valid 2 ⟨7, 44466, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28259. -/
noncomputable def v28259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44466 group7_44466_valid 3 ⟨7, 44466, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28260. -/
noncomputable def v28260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44466 group7_44466_valid 4 ⟨7, 44466, 1, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28261. -/
noncomputable def v28261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44466 group7_44466_valid 5 ⟨7, 44466, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28262. -/
noncomputable def v28262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44466 group7_44466_valid 6 ⟨7, 44466, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28263. -/
noncomputable def v28263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44466 group7_44466_valid 7 ⟨7, 44466, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28264. -/
noncomputable def v28264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44466 group7_44466_valid 8 ⟨7, 44466, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28265. -/
noncomputable def v28265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44466 group7_44466_valid 9 ⟨7, 44466, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28266. -/
noncomputable def v28266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44466 group7_44466_valid 10 ⟨7, 44466, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28267. -/
noncomputable def v28267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44466 group7_44466_valid 11 ⟨7, 44466, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28268. -/
noncomputable def v28268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44466 group7_44466_valid 12 ⟨7, 44466, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28269. -/
noncomputable def v28269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44466 group7_44466_valid 13 ⟨7, 44466, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28270. -/
noncomputable def v28270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44466 group7_44466_valid 14 ⟨7, 44466, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28271. -/
noncomputable def v28271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44466 group7_44466_valid 15 ⟨7, 44466, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28272. -/
noncomputable def v28272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44466 group7_44466_valid 16 ⟨7, 44466, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28273. -/
noncomputable def v28273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44466 group7_44466_valid 17 ⟨7, 44466, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28274. -/
noncomputable def v28274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44466 group7_44466_valid 18 ⟨7, 44466, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28275. -/
noncomputable def v28275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44466 group7_44466_valid 19 ⟨7, 44466, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28276. -/
noncomputable def v28276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44466 group7_44466_valid 20 ⟨7, 44466, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28277. -/
noncomputable def v28277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44466 group7_44466_valid 21 ⟨7, 44466, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28278. -/
noncomputable def v28278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44466 group7_44466_valid 22 ⟨7, 44466, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28279. -/
noncomputable def v28279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44466 group7_44466_valid 23 ⟨7, 44466, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28280. -/
noncomputable def v28280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44466 group7_44466_valid 24 ⟨7, 44466, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44467. -/
noncomputable def group7Mask44467 : List PatternKey := [⟨7, 44467, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44467, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44467, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467,
    0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 1, 4,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 1, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44467, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44467, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 1, 13, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44467, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44467, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44467, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467,
    4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 5, 5,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 5, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 5, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 44467, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44467, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩]
theorem group7_44467_valid : ∀ k ∈ group7Mask44467, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44467 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 28281. -/
noncomputable def v28281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44467 group7_44467_valid 0 ⟨7, 44467, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28282. -/
noncomputable def v28282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44467 group7_44467_valid 1 ⟨7, 44467, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28283. -/
noncomputable def v28283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44467 group7_44467_valid 2 ⟨7, 44467, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28284. -/
noncomputable def v28284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44467 group7_44467_valid 3 ⟨7, 44467, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28285. -/
noncomputable def v28285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44467 group7_44467_valid 4 ⟨7, 44467, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28286. -/
noncomputable def v28286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44467 group7_44467_valid 5 ⟨7, 44467, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28287. -/
noncomputable def v28287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44467 group7_44467_valid 6 ⟨7, 44467, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28288. -/
noncomputable def v28288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44467 group7_44467_valid 7 ⟨7, 44467, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28289. -/
noncomputable def v28289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44467 group7_44467_valid 8 ⟨7, 44467, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28290. -/
noncomputable def v28290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44467 group7_44467_valid 9 ⟨7, 44467, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28291. -/
noncomputable def v28291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44467 group7_44467_valid 10 ⟨7, 44467, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28292. -/
noncomputable def v28292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44467 group7_44467_valid 11 ⟨7, 44467, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28293. -/
noncomputable def v28293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44467 group7_44467_valid 12 ⟨7, 44467, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28294. -/
noncomputable def v28294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44467 group7_44467_valid 13 ⟨7, 44467, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28295. -/
noncomputable def v28295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44467 group7_44467_valid 14 ⟨7, 44467, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28296. -/
noncomputable def v28296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44467 group7_44467_valid 15 ⟨7, 44467, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28297. -/
noncomputable def v28297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44467 group7_44467_valid 16 ⟨7, 44467, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28298. -/
noncomputable def v28298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44467 group7_44467_valid 17 ⟨7, 44467, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28299. -/
noncomputable def v28299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44467 group7_44467_valid 18 ⟨7, 44467, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28300. -/
noncomputable def v28300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44467 group7_44467_valid 19 ⟨7, 44467, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28301. -/
noncomputable def v28301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44467 group7_44467_valid 20 ⟨7, 44467, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28302. -/
noncomputable def v28302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44467 group7_44467_valid 21 ⟨7, 44467, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28303. -/
noncomputable def v28303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44467 group7_44467_valid 22 ⟨7, 44467, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28304. -/
noncomputable def v28304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44467 group7_44467_valid 23 ⟨7, 44467, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28305. -/
noncomputable def v28305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44467 group7_44467_valid 24 ⟨7, 44467, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28306. -/
noncomputable def v28306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44467 group7_44467_valid 25 ⟨7, 44467, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28307. -/
noncomputable def v28307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44467 group7_44467_valid 26 ⟨7, 44467, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28308. -/
noncomputable def v28308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44467 group7_44467_valid 27 ⟨7, 44467, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28309. -/
noncomputable def v28309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44467 group7_44467_valid 28 ⟨7, 44467, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28310. -/
noncomputable def v28310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44467 group7_44467_valid 29 ⟨7, 44467, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28311. -/
noncomputable def v28311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44467 group7_44467_valid 30 ⟨7, 44467, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28312. -/
noncomputable def v28312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 0 ⟨7, 44470, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28313. -/
noncomputable def v28313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 1 ⟨7, 44470, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28314. -/
noncomputable def v28314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 2 ⟨7, 44470, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28315. -/
noncomputable def v28315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 3 ⟨7, 44470, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28316. -/
noncomputable def v28316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 4 ⟨7, 44470, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28317. -/
noncomputable def v28317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 5 ⟨7, 44470, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28318. -/
noncomputable def v28318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 6 ⟨7, 44470, 1, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28319. -/
noncomputable def v28319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 7 ⟨7, 44470, 1, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28320. -/
noncomputable def v28320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 8 ⟨7, 44470, 1, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28321. -/
noncomputable def v28321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 9 ⟨7, 44470, 1, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28322. -/
noncomputable def v28322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 10 ⟨7, 44470, 2, 2, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28323. -/
noncomputable def v28323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 11 ⟨7, 44470, 2, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28324. -/
noncomputable def v28324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 12 ⟨7, 44470, 2, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28325. -/
noncomputable def v28325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 13 ⟨7, 44470, 2, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28326. -/
noncomputable def v28326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 14 ⟨7, 44470, 2, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28327. -/
noncomputable def v28327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 15 ⟨7, 44470, 2, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28328. -/
noncomputable def v28328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 16 ⟨7, 44470, 2, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28329. -/
noncomputable def v28329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 17 ⟨7, 44470, 2, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28330. -/
noncomputable def v28330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 18 ⟨7, 44470, 2, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28331. -/
noncomputable def v28331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 19 ⟨7, 44470, 4, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28332. -/
noncomputable def v28332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 20 ⟨7, 44470, 4, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28333. -/
noncomputable def v28333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 21 ⟨7, 44470, 4, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28334. -/
noncomputable def v28334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 22 ⟨7, 44470, 4, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28335. -/
noncomputable def v28335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 23 ⟨7, 44470, 4, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28336. -/
noncomputable def v28336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 24 ⟨7, 44470, 4, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28337. -/
noncomputable def v28337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 25 ⟨7, 44470, 4, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28338. -/
noncomputable def v28338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 26 ⟨7, 44470, 4, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28339. -/
noncomputable def v28339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 27 ⟨7, 44470, 5, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28340. -/
noncomputable def v28340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 28 ⟨7, 44470, 5, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28341. -/
noncomputable def v28341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 29 ⟨7, 44470, 5, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28342. -/
noncomputable def v28342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 30 ⟨7, 44470, 5, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28343. -/
noncomputable def v28343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 31 ⟨7, 44470, 5, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28344. -/
noncomputable def v28344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 32 ⟨7, 44470, 5, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28345. -/
noncomputable def v28345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 33 ⟨7, 44470, 5, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28346. -/
noncomputable def v28346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 34 ⟨7, 44470, 7, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28347. -/
noncomputable def v28347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 35 ⟨7, 44470, 7, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28348. -/
noncomputable def v28348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 36 ⟨7, 44470, 7, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28349. -/
noncomputable def v28349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 37 ⟨7, 44470, 7, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28350. -/
noncomputable def v28350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 38 ⟨7, 44470, 7, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28351. -/
noncomputable def v28351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 39 ⟨7, 44470, 7, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28352. -/
noncomputable def v28352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 40 ⟨7, 44470, 8, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28353. -/
noncomputable def v28353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 41 ⟨7, 44470, 8, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28354. -/
noncomputable def v28354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 42 ⟨7, 44470, 8, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28355. -/
noncomputable def v28355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 43 ⟨7, 44470, 8, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28356. -/
noncomputable def v28356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 44 ⟨7, 44470, 8, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28357. -/
noncomputable def v28357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 45 ⟨7, 44470, 10, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28358. -/
noncomputable def v28358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 46 ⟨7, 44470, 10, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28359. -/
noncomputable def v28359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 47 ⟨7, 44470, 10, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28360. -/
noncomputable def v28360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 48 ⟨7, 44470, 10, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28361. -/
noncomputable def v28361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 49 ⟨7, 44470, 11, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28362. -/
noncomputable def v28362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 50 ⟨7, 44470, 11, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28363. -/
noncomputable def v28363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 51 ⟨7, 44470, 11, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28364. -/
noncomputable def v28364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 52 ⟨7, 44470, 13, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28365. -/
noncomputable def v28365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 53 ⟨7, 44470, 13, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28366. -/
noncomputable def v28366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470
    EN.Certificate.ReplayTargetKeys.Mask0044470.keys44470_valid 54 ⟨7, 44470, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28367. -/
noncomputable def v28367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 0 ⟨7, 44471, 0, 0, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28368. -/
noncomputable def v28368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 1 ⟨7, 44471, 0, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28369. -/
noncomputable def v28369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 2 ⟨7, 44471, 0, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28370. -/
noncomputable def v28370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 3 ⟨7, 44471, 0, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28371. -/
noncomputable def v28371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 4 ⟨7, 44471, 0, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28372. -/
noncomputable def v28372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 5 ⟨7, 44471, 0, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28373. -/
noncomputable def v28373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 6 ⟨7, 44471, 0, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28374. -/
noncomputable def v28374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 7 ⟨7, 44471, 0, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28375. -/
noncomputable def v28375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 8 ⟨7, 44471, 0, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28376. -/
noncomputable def v28376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 9 ⟨7, 44471, 0, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28377. -/
noncomputable def v28377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 10 ⟨7, 44471, 0, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28378. -/
noncomputable def v28378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 11 ⟨7, 44471, 1, 1, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28379. -/
noncomputable def v28379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 12 ⟨7, 44471, 1, 2, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28380. -/
noncomputable def v28380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 13 ⟨7, 44471, 1, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28381. -/
noncomputable def v28381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 14 ⟨7, 44471, 1, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28382. -/
noncomputable def v28382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 15 ⟨7, 44471, 1, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28383. -/
noncomputable def v28383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 16 ⟨7, 44471, 1, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28384. -/
noncomputable def v28384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 17 ⟨7, 44471, 1, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28385. -/
noncomputable def v28385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 18 ⟨7, 44471, 1, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28386. -/
noncomputable def v28386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 19 ⟨7, 44471, 1, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28387. -/
noncomputable def v28387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 20 ⟨7, 44471, 1, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28388. -/
noncomputable def v28388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 21 ⟨7, 44471, 2, 2, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28389. -/
noncomputable def v28389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 22 ⟨7, 44471, 2, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28390. -/
noncomputable def v28390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 23 ⟨7, 44471, 2, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28391. -/
noncomputable def v28391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 24 ⟨7, 44471, 2, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28392. -/
noncomputable def v28392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 25 ⟨7, 44471, 2, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28393. -/
noncomputable def v28393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 26 ⟨7, 44471, 2, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28394. -/
noncomputable def v28394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 27 ⟨7, 44471, 2, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28395. -/
noncomputable def v28395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 28 ⟨7, 44471, 2, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28396. -/
noncomputable def v28396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 29 ⟨7, 44471, 2, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28397. -/
noncomputable def v28397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 30 ⟨7, 44471, 4, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28398. -/
noncomputable def v28398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 31 ⟨7, 44471, 4, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28399. -/
noncomputable def v28399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 32 ⟨7, 44471, 4, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28400. -/
noncomputable def v28400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 33 ⟨7, 44471, 4, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28401. -/
noncomputable def v28401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 34 ⟨7, 44471, 4, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28402. -/
noncomputable def v28402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 35 ⟨7, 44471, 4, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28403. -/
noncomputable def v28403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 36 ⟨7, 44471, 4, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28404. -/
noncomputable def v28404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 37 ⟨7, 44471, 4, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28405. -/
noncomputable def v28405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 38 ⟨7, 44471, 5, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28406. -/
noncomputable def v28406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 39 ⟨7, 44471, 5, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28407. -/
noncomputable def v28407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 40 ⟨7, 44471, 5, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28408. -/
noncomputable def v28408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 41 ⟨7, 44471, 5, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28409. -/
noncomputable def v28409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 42 ⟨7, 44471, 5, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28410. -/
noncomputable def v28410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 43 ⟨7, 44471, 5, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28411. -/
noncomputable def v28411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 44 ⟨7, 44471, 5, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28412. -/
noncomputable def v28412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 45 ⟨7, 44471, 7, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28413. -/
noncomputable def v28413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 46 ⟨7, 44471, 7, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28414. -/
noncomputable def v28414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 47 ⟨7, 44471, 7, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28415. -/
noncomputable def v28415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 48 ⟨7, 44471, 7, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28416. -/
noncomputable def v28416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 49 ⟨7, 44471, 7, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28417. -/
noncomputable def v28417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 50 ⟨7, 44471, 7, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28418. -/
noncomputable def v28418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 51 ⟨7, 44471, 8, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28419. -/
noncomputable def v28419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 52 ⟨7, 44471, 8, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28420. -/
noncomputable def v28420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 53 ⟨7, 44471, 8, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28421. -/
noncomputable def v28421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 54 ⟨7, 44471, 8, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28422. -/
noncomputable def v28422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 55 ⟨7, 44471, 8, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28423. -/
noncomputable def v28423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 56 ⟨7, 44471, 10, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28424. -/
noncomputable def v28424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 57 ⟨7, 44471, 10, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28425. -/
noncomputable def v28425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 58 ⟨7, 44471, 10, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28426. -/
noncomputable def v28426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 59 ⟨7, 44471, 10, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28427. -/
noncomputable def v28427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 60 ⟨7, 44471, 11, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28428. -/
noncomputable def v28428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 61 ⟨7, 44471, 11, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28429. -/
noncomputable def v28429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 62 ⟨7, 44471, 11, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28430. -/
noncomputable def v28430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 63 ⟨7, 44471, 13, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28431. -/
noncomputable def v28431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 64 ⟨7, 44471, 13, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28432. -/
noncomputable def v28432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471
    EN.Certificate.ReplayTargetKeys.Mask0044471.keys44471_valid 65 ⟨7, 44471, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44472. -/
noncomputable def group7Mask44472 : List PatternKey := [⟨7, 44472, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44472, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44472, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472,
    3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 3, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 4, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44472, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44472, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 44472, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44472, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472,
    5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 5, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 5, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 7, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 44472, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44472, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 7, 13, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44472, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44472, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472,
    8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 10,
    10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 10, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 11, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 11, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44472, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 13, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 44472, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_44472_valid : ∀ k ∈ group7Mask44472, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44472 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 28433. -/
noncomputable def v28433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 0 ⟨7, 44472, 3, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28434. -/
noncomputable def v28434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 1 ⟨7, 44472, 3, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28435. -/
noncomputable def v28435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 2 ⟨7, 44472, 3, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28436. -/
noncomputable def v28436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 3 ⟨7, 44472, 3, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28437. -/
noncomputable def v28437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 4 ⟨7, 44472, 3, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28438. -/
noncomputable def v28438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 5 ⟨7, 44472, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28439. -/
noncomputable def v28439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 6 ⟨7, 44472, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28440. -/
noncomputable def v28440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 7 ⟨7, 44472, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28441. -/
noncomputable def v28441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 8 ⟨7, 44472, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28442. -/
noncomputable def v28442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 9 ⟨7, 44472, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28443. -/
noncomputable def v28443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 10 ⟨7, 44472, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28444. -/
noncomputable def v28444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 11 ⟨7, 44472, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28445. -/
noncomputable def v28445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 12 ⟨7, 44472, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28446. -/
noncomputable def v28446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 13 ⟨7, 44472, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28447. -/
noncomputable def v28447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 14 ⟨7, 44472, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28448. -/
noncomputable def v28448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 15 ⟨7, 44472, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28449. -/
noncomputable def v28449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 16 ⟨7, 44472, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28450. -/
noncomputable def v28450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 17 ⟨7, 44472, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28451. -/
noncomputable def v28451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 18 ⟨7, 44472, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28452. -/
noncomputable def v28452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 19 ⟨7, 44472, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28453. -/
noncomputable def v28453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 20 ⟨7, 44472, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28454. -/
noncomputable def v28454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 21 ⟨7, 44472, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28455. -/
noncomputable def v28455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 22 ⟨7, 44472, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28456. -/
noncomputable def v28456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 23 ⟨7, 44472, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28457. -/
noncomputable def v28457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 24 ⟨7, 44472, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28458. -/
noncomputable def v28458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 25 ⟨7, 44472, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28459. -/
noncomputable def v28459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 26 ⟨7, 44472, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28460. -/
noncomputable def v28460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 27 ⟨7, 44472, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28461. -/
noncomputable def v28461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 28 ⟨7, 44472, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28462. -/
noncomputable def v28462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 29 ⟨7, 44472, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28463. -/
noncomputable def v28463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 30 ⟨7, 44472, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28464. -/
noncomputable def v28464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 31 ⟨7, 44472, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28465. -/
noncomputable def v28465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 32 ⟨7, 44472, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28466. -/
noncomputable def v28466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 33 ⟨7, 44472, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28467. -/
noncomputable def v28467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 34 ⟨7, 44472, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28468. -/
noncomputable def v28468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 35 ⟨7, 44472, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28469. -/
noncomputable def v28469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 36 ⟨7, 44472, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28470. -/
noncomputable def v28470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 37 ⟨7, 44472, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28471. -/
noncomputable def v28471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 38 ⟨7, 44472, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28472. -/
noncomputable def v28472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 39 ⟨7, 44472, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28473. -/
noncomputable def v28473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 40 ⟨7, 44472, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28474. -/
noncomputable def v28474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 41 ⟨7, 44472, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28475. -/
noncomputable def v28475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 42 ⟨7, 44472, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28476. -/
noncomputable def v28476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 43 ⟨7, 44472, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28477. -/
noncomputable def v28477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44472 group7_44472_valid 44 ⟨7, 44472, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44473. -/
noncomputable def group7Mask44473 : List PatternKey := [⟨7, 44473, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44473, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44473, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473,
    0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 0, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 0, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44473, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 3, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44473, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44473, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473,
    3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 4, 5,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 4, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44473, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44473, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 4, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44473, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44473, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473,
    5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 5, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 7, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44473, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 7, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44473, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 7, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44473, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44473, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44473, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44473, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44473, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44473, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44473, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44473, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_44473_valid : ∀ k ∈ group7Mask44473, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44473 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 28478. -/
noncomputable def v28478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 0 ⟨7, 44473, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28479. -/
noncomputable def v28479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 1 ⟨7, 44473, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28480. -/
noncomputable def v28480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 2 ⟨7, 44473, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28481. -/
noncomputable def v28481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 3 ⟨7, 44473, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28482. -/
noncomputable def v28482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 4 ⟨7, 44473, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28483. -/
noncomputable def v28483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 5 ⟨7, 44473, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28484. -/
noncomputable def v28484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 6 ⟨7, 44473, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28485. -/
noncomputable def v28485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 7 ⟨7, 44473, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28486. -/
noncomputable def v28486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 8 ⟨7, 44473, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28487. -/
noncomputable def v28487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 9 ⟨7, 44473, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28488. -/
noncomputable def v28488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 10 ⟨7, 44473, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28489. -/
noncomputable def v28489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 11 ⟨7, 44473, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28490. -/
noncomputable def v28490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 12 ⟨7, 44473, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28491. -/
noncomputable def v28491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 13 ⟨7, 44473, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28492. -/
noncomputable def v28492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 14 ⟨7, 44473, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28493. -/
noncomputable def v28493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 15 ⟨7, 44473, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28494. -/
noncomputable def v28494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 16 ⟨7, 44473, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28495. -/
noncomputable def v28495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 17 ⟨7, 44473, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28496. -/
noncomputable def v28496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 18 ⟨7, 44473, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28497. -/
noncomputable def v28497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 19 ⟨7, 44473, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28498. -/
noncomputable def v28498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 20 ⟨7, 44473, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28499. -/
noncomputable def v28499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 21 ⟨7, 44473, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28500. -/
noncomputable def v28500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 22 ⟨7, 44473, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28501. -/
noncomputable def v28501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 23 ⟨7, 44473, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28502. -/
noncomputable def v28502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 24 ⟨7, 44473, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28503. -/
noncomputable def v28503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 25 ⟨7, 44473, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28504. -/
noncomputable def v28504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 26 ⟨7, 44473, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28505. -/
noncomputable def v28505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 27 ⟨7, 44473, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28506. -/
noncomputable def v28506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 28 ⟨7, 44473, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28507. -/
noncomputable def v28507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 29 ⟨7, 44473, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28508. -/
noncomputable def v28508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 30 ⟨7, 44473, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28509. -/
noncomputable def v28509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 31 ⟨7, 44473, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28510. -/
noncomputable def v28510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 32 ⟨7, 44473, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28511. -/
noncomputable def v28511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 33 ⟨7, 44473, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28512. -/
noncomputable def v28512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 34 ⟨7, 44473, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28513. -/
noncomputable def v28513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 35 ⟨7, 44473, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28514. -/
noncomputable def v28514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 36 ⟨7, 44473, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28515. -/
noncomputable def v28515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 37 ⟨7, 44473, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28516. -/
noncomputable def v28516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 38 ⟨7, 44473, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28517. -/
noncomputable def v28517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 39 ⟨7, 44473, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28518. -/
noncomputable def v28518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 40 ⟨7, 44473, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28519. -/
noncomputable def v28519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 41 ⟨7, 44473, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28520. -/
noncomputable def v28520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 42 ⟨7, 44473, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28521. -/
noncomputable def v28521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 43 ⟨7, 44473, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28522. -/
noncomputable def v28522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 44 ⟨7, 44473, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28523. -/
noncomputable def v28523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 45 ⟨7, 44473, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28524. -/
noncomputable def v28524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 46 ⟨7, 44473, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28525. -/
noncomputable def v28525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 47 ⟨7, 44473, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28526. -/
noncomputable def v28526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 48 ⟨7, 44473, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28527. -/
noncomputable def v28527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 49 ⟨7, 44473, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28528. -/
noncomputable def v28528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 50 ⟨7, 44473, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28529. -/
noncomputable def v28529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 51 ⟨7, 44473, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28530. -/
noncomputable def v28530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 52 ⟨7, 44473, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28531. -/
noncomputable def v28531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 53 ⟨7, 44473, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28532. -/
noncomputable def v28532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44473 group7_44473_valid 54 ⟨7, 44473, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
end EN.Certificate.SharedKeys
