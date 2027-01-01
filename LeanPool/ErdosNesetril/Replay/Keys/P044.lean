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
/-- The canonical keys on 7 active vertices and adjacency mask 43885. -/
noncomputable def group7Mask43885 : List PatternKey := [⟨7, 43885, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 43885, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43885, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885,
    0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 0, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 0, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43885, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 2, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 43885, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43885, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885,
    2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 3, 5,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 3, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43885, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43885, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 3, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 43885, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43885, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885,
    5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 5, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 6, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43885, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43885, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 6, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 43885, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43885, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885,
    8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 9, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 9, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 11, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43885, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 13, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 43885, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩]
theorem group7_43885_valid : ∀ k ∈ group7Mask43885, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (43885 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 25865. -/
noncomputable def v25865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 0 ⟨7, 43885, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25866. -/
noncomputable def v25866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 1 ⟨7, 43885, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25867. -/
noncomputable def v25867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 2 ⟨7, 43885, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25868. -/
noncomputable def v25868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 3 ⟨7, 43885, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25869. -/
noncomputable def v25869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 4 ⟨7, 43885, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25870. -/
noncomputable def v25870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 5 ⟨7, 43885, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25871. -/
noncomputable def v25871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 6 ⟨7, 43885, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25872. -/
noncomputable def v25872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 7 ⟨7, 43885, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25873. -/
noncomputable def v25873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 8 ⟨7, 43885, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25874. -/
noncomputable def v25874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 9 ⟨7, 43885, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25875. -/
noncomputable def v25875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 10 ⟨7, 43885, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25876. -/
noncomputable def v25876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 11 ⟨7, 43885, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25877. -/
noncomputable def v25877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 12 ⟨7, 43885, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25878. -/
noncomputable def v25878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 13 ⟨7, 43885, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25879. -/
noncomputable def v25879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 14 ⟨7, 43885, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25880. -/
noncomputable def v25880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 15 ⟨7, 43885, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25881. -/
noncomputable def v25881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 16 ⟨7, 43885, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25882. -/
noncomputable def v25882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 17 ⟨7, 43885, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25883. -/
noncomputable def v25883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 18 ⟨7, 43885, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25884. -/
noncomputable def v25884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 19 ⟨7, 43885, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25885. -/
noncomputable def v25885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 20 ⟨7, 43885, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25886. -/
noncomputable def v25886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 21 ⟨7, 43885, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25887. -/
noncomputable def v25887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 22 ⟨7, 43885, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25888. -/
noncomputable def v25888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 23 ⟨7, 43885, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25889. -/
noncomputable def v25889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 24 ⟨7, 43885, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25890. -/
noncomputable def v25890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 25 ⟨7, 43885, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25891. -/
noncomputable def v25891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 26 ⟨7, 43885, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25892. -/
noncomputable def v25892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 27 ⟨7, 43885, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25893. -/
noncomputable def v25893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 28 ⟨7, 43885, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25894. -/
noncomputable def v25894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 29 ⟨7, 43885, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25895. -/
noncomputable def v25895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 30 ⟨7, 43885, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25896. -/
noncomputable def v25896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 31 ⟨7, 43885, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25897. -/
noncomputable def v25897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 32 ⟨7, 43885, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25898. -/
noncomputable def v25898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 33 ⟨7, 43885, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25899. -/
noncomputable def v25899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 34 ⟨7, 43885, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25900. -/
noncomputable def v25900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 35 ⟨7, 43885, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25901. -/
noncomputable def v25901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 36 ⟨7, 43885, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25902. -/
noncomputable def v25902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 37 ⟨7, 43885, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25903. -/
noncomputable def v25903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 38 ⟨7, 43885, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25904. -/
noncomputable def v25904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 39 ⟨7, 43885, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25905. -/
noncomputable def v25905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 40 ⟨7, 43885, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25906. -/
noncomputable def v25906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 41 ⟨7, 43885, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25907. -/
noncomputable def v25907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 42 ⟨7, 43885, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25908. -/
noncomputable def v25908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 43 ⟨7, 43885, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25909. -/
noncomputable def v25909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 44 ⟨7, 43885, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25910. -/
noncomputable def v25910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 45 ⟨7, 43885, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25911. -/
noncomputable def v25911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 46 ⟨7, 43885, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25912. -/
noncomputable def v25912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 47 ⟨7, 43885, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25913. -/
noncomputable def v25913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 48 ⟨7, 43885, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25914. -/
noncomputable def v25914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 49 ⟨7, 43885, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25915. -/
noncomputable def v25915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 50 ⟨7, 43885, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25916. -/
noncomputable def v25916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 51 ⟨7, 43885, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25917. -/
noncomputable def v25917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 52 ⟨7, 43885, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25918. -/
noncomputable def v25918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 53 ⟨7, 43885, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25919. -/
noncomputable def v25919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43885 group7_43885_valid 54 ⟨7, 43885, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 43887. -/
noncomputable def group7Mask43887 : List PatternKey := [⟨7, 43887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 43887, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43887, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43887,
    0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43887, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43887, 0, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43887, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43887, 0, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43887, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43887, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43887, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43887, 2, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 43887, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43887, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43887, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43887, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43887,
    2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43887, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43887, 5, 5,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43887, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43887, 5, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43887, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43887, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43887, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43887, 6, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 43887, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43887, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43887, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43887, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43887,
    8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43887, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43887, 8, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43887, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43887, 9, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43887, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43887, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩]
theorem group7_43887_valid : ∀ k ∈ group7Mask43887, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (43887 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 25920. -/
noncomputable def v25920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 0 ⟨7, 43887, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25921. -/
noncomputable def v25921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 1 ⟨7, 43887, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25922. -/
noncomputable def v25922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 2 ⟨7, 43887, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25923. -/
noncomputable def v25923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 3 ⟨7, 43887, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25924. -/
noncomputable def v25924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 4 ⟨7, 43887, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25925. -/
noncomputable def v25925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 5 ⟨7, 43887, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25926. -/
noncomputable def v25926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 6 ⟨7, 43887, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25927. -/
noncomputable def v25927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 7 ⟨7, 43887, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25928. -/
noncomputable def v25928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 8 ⟨7, 43887, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25929. -/
noncomputable def v25929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 9 ⟨7, 43887, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25930. -/
noncomputable def v25930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 10 ⟨7, 43887, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25931. -/
noncomputable def v25931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 11 ⟨7, 43887, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25932. -/
noncomputable def v25932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 12 ⟨7, 43887, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25933. -/
noncomputable def v25933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 13 ⟨7, 43887, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25934. -/
noncomputable def v25934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 14 ⟨7, 43887, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25935. -/
noncomputable def v25935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 15 ⟨7, 43887, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25936. -/
noncomputable def v25936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 16 ⟨7, 43887, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25937. -/
noncomputable def v25937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 17 ⟨7, 43887, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25938. -/
noncomputable def v25938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 18 ⟨7, 43887, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25939. -/
noncomputable def v25939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 19 ⟨7, 43887, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25940. -/
noncomputable def v25940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 20 ⟨7, 43887, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25941. -/
noncomputable def v25941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 21 ⟨7, 43887, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25942. -/
noncomputable def v25942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 22 ⟨7, 43887, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25943. -/
noncomputable def v25943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 23 ⟨7, 43887, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25944. -/
noncomputable def v25944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 24 ⟨7, 43887, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25945. -/
noncomputable def v25945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 25 ⟨7, 43887, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25946. -/
noncomputable def v25946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 26 ⟨7, 43887, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25947. -/
noncomputable def v25947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 27 ⟨7, 43887, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25948. -/
noncomputable def v25948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 28 ⟨7, 43887, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25949. -/
noncomputable def v25949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 29 ⟨7, 43887, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25950. -/
noncomputable def v25950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 30 ⟨7, 43887, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25951. -/
noncomputable def v25951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 31 ⟨7, 43887, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25952. -/
noncomputable def v25952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 32 ⟨7, 43887, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25953. -/
noncomputable def v25953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 33 ⟨7, 43887, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25954. -/
noncomputable def v25954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 34 ⟨7, 43887, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25955. -/
noncomputable def v25955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 35 ⟨7, 43887, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25956. -/
noncomputable def v25956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 36 ⟨7, 43887, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25957. -/
noncomputable def v25957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43887 group7_43887_valid 37 ⟨7, 43887, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 43888. -/
noncomputable def group7Mask43888 : List PatternKey := [⟨7, 43888, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 43888, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43888, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43888, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43888, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43888,
    4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43888, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43888, 5, 6,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43888, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43888, 5, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43888, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43888, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43888, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43888, 6, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 43888, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43888, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43888, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43888, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43888,
    8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43888, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43888, 9, 9,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43888, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43888, 9, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 43888, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_43888_valid : ∀ k ∈ group7Mask43888, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (43888 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 25958. -/
noncomputable def v25958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43888 group7_43888_valid 0 ⟨7, 43888, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25959. -/
noncomputable def v25959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43888 group7_43888_valid 1 ⟨7, 43888, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25960. -/
noncomputable def v25960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43888 group7_43888_valid 2 ⟨7, 43888, 4, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25961. -/
noncomputable def v25961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43888 group7_43888_valid 3 ⟨7, 43888, 4, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25962. -/
noncomputable def v25962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43888 group7_43888_valid 4 ⟨7, 43888, 4, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25963. -/
noncomputable def v25963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43888 group7_43888_valid 5 ⟨7, 43888, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25964. -/
noncomputable def v25964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43888 group7_43888_valid 6 ⟨7, 43888, 5, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25965. -/
noncomputable def v25965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43888 group7_43888_valid 7 ⟨7, 43888, 5, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25966. -/
noncomputable def v25966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43888 group7_43888_valid 8 ⟨7, 43888, 5, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25967. -/
noncomputable def v25967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43888 group7_43888_valid 9 ⟨7, 43888, 5, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25968. -/
noncomputable def v25968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43888 group7_43888_valid 10 ⟨7, 43888, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25969. -/
noncomputable def v25969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43888 group7_43888_valid 11 ⟨7, 43888, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25970. -/
noncomputable def v25970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43888 group7_43888_valid 12 ⟨7, 43888, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25971. -/
noncomputable def v25971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43888 group7_43888_valid 13 ⟨7, 43888, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25972. -/
noncomputable def v25972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43888 group7_43888_valid 14 ⟨7, 43888, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25973. -/
noncomputable def v25973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43888 group7_43888_valid 15 ⟨7, 43888, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25974. -/
noncomputable def v25974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43888 group7_43888_valid 16 ⟨7, 43888, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25975. -/
noncomputable def v25975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43888 group7_43888_valid 17 ⟨7, 43888, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25976. -/
noncomputable def v25976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43888 group7_43888_valid 18 ⟨7, 43888, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25977. -/
noncomputable def v25977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43888 group7_43888_valid 19 ⟨7, 43888, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25978. -/
noncomputable def v25978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43888 group7_43888_valid 20 ⟨7, 43888, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25979. -/
noncomputable def v25979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43888 group7_43888_valid 21 ⟨7, 43888, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25980. -/
noncomputable def v25980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43888 group7_43888_valid 22 ⟨7, 43888, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25981. -/
noncomputable def v25981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43888 group7_43888_valid 23 ⟨7, 43888, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 43889. -/
noncomputable def group7Mask43889 : List PatternKey := [⟨7, 43889, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 43889, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43889, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889,
    0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 0, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 4, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43889, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 43889, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 43889, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43889, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889,
    5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 5, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 5, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43889, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43889, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 6, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 43889, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43889, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889,
    8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 8, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 9, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43889, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 9, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43889, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 43889, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 43889, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43889, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_43889_valid : ∀ k ∈ group7Mask43889, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (43889 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 25982. -/
noncomputable def v25982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 0 ⟨7, 43889, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25983. -/
noncomputable def v25983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 1 ⟨7, 43889, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25984. -/
noncomputable def v25984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 2 ⟨7, 43889, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25985. -/
noncomputable def v25985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 3 ⟨7, 43889, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25986. -/
noncomputable def v25986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 4 ⟨7, 43889, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25987. -/
noncomputable def v25987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 5 ⟨7, 43889, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25988. -/
noncomputable def v25988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 6 ⟨7, 43889, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25989. -/
noncomputable def v25989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 7 ⟨7, 43889, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25990. -/
noncomputable def v25990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 8 ⟨7, 43889, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25991. -/
noncomputable def v25991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 9 ⟨7, 43889, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25992. -/
noncomputable def v25992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 10 ⟨7, 43889, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25993. -/
noncomputable def v25993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 11 ⟨7, 43889, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25994. -/
noncomputable def v25994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 12 ⟨7, 43889, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25995. -/
noncomputable def v25995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 13 ⟨7, 43889, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25996. -/
noncomputable def v25996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 14 ⟨7, 43889, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25997. -/
noncomputable def v25997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 15 ⟨7, 43889, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25998. -/
noncomputable def v25998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 16 ⟨7, 43889, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25999. -/
noncomputable def v25999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 17 ⟨7, 43889, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26000. -/
noncomputable def v26000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 18 ⟨7, 43889, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26001. -/
noncomputable def v26001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 19 ⟨7, 43889, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26002. -/
noncomputable def v26002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 20 ⟨7, 43889, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26003. -/
noncomputable def v26003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 21 ⟨7, 43889, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26004. -/
noncomputable def v26004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 22 ⟨7, 43889, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26005. -/
noncomputable def v26005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 23 ⟨7, 43889, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26006. -/
noncomputable def v26006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 24 ⟨7, 43889, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26007. -/
noncomputable def v26007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 25 ⟨7, 43889, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26008. -/
noncomputable def v26008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 26 ⟨7, 43889, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26009. -/
noncomputable def v26009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 27 ⟨7, 43889, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26010. -/
noncomputable def v26010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 28 ⟨7, 43889, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26011. -/
noncomputable def v26011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 29 ⟨7, 43889, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26012. -/
noncomputable def v26012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 30 ⟨7, 43889, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26013. -/
noncomputable def v26013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 31 ⟨7, 43889, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26014. -/
noncomputable def v26014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 32 ⟨7, 43889, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26015. -/
noncomputable def v26015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 33 ⟨7, 43889, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26016. -/
noncomputable def v26016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 34 ⟨7, 43889, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26017. -/
noncomputable def v26017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 35 ⟨7, 43889, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26018. -/
noncomputable def v26018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 36 ⟨7, 43889, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26019. -/
noncomputable def v26019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 37 ⟨7, 43889, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26020. -/
noncomputable def v26020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 38 ⟨7, 43889, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26021. -/
noncomputable def v26021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 39 ⟨7, 43889, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26022. -/
noncomputable def v26022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 40 ⟨7, 43889, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26023. -/
noncomputable def v26023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 41 ⟨7, 43889, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26024. -/
noncomputable def v26024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 42 ⟨7, 43889, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26025. -/
noncomputable def v26025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 43 ⟨7, 43889, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26026. -/
noncomputable def v26026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43889 group7_43889_valid 44 ⟨7, 43889, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 43891. -/
noncomputable def group7Mask43891 : List PatternKey := [⟨7, 43891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 43891, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43891, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43891, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43891,
    0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43891, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43891, 0, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43891, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43891, 0, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 43891, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43891, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43891, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43891, 4, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 43891, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43891, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43891, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43891,
    5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43891, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43891, 5, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43891, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43891, 6, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43891, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43891, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43891, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43891, 8, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 43891, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43891, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43891, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43891, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43891,
    9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43891, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43891, 15,
    15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_43891_valid : ∀ k ∈ group7Mask43891, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (43891 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 26027. -/
noncomputable def v26027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 0 ⟨7, 43891, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26028. -/
noncomputable def v26028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 1 ⟨7, 43891, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26029. -/
noncomputable def v26029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 2 ⟨7, 43891, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26030. -/
noncomputable def v26030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 3 ⟨7, 43891, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26031. -/
noncomputable def v26031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 4 ⟨7, 43891, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26032. -/
noncomputable def v26032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 5 ⟨7, 43891, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26033. -/
noncomputable def v26033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 6 ⟨7, 43891, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26034. -/
noncomputable def v26034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 7 ⟨7, 43891, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26035. -/
noncomputable def v26035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 8 ⟨7, 43891, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26036. -/
noncomputable def v26036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 9 ⟨7, 43891, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26037. -/
noncomputable def v26037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 10 ⟨7, 43891, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26038. -/
noncomputable def v26038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 11 ⟨7, 43891, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26039. -/
noncomputable def v26039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 12 ⟨7, 43891, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26040. -/
noncomputable def v26040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 13 ⟨7, 43891, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26041. -/
noncomputable def v26041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 14 ⟨7, 43891, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26042. -/
noncomputable def v26042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 15 ⟨7, 43891, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26043. -/
noncomputable def v26043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 16 ⟨7, 43891, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26044. -/
noncomputable def v26044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 17 ⟨7, 43891, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26045. -/
noncomputable def v26045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 18 ⟨7, 43891, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26046. -/
noncomputable def v26046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 19 ⟨7, 43891, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26047. -/
noncomputable def v26047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 20 ⟨7, 43891, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26048. -/
noncomputable def v26048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 21 ⟨7, 43891, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26049. -/
noncomputable def v26049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 22 ⟨7, 43891, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26050. -/
noncomputable def v26050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 23 ⟨7, 43891, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26051. -/
noncomputable def v26051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 24 ⟨7, 43891, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26052. -/
noncomputable def v26052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 25 ⟨7, 43891, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26053. -/
noncomputable def v26053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 26 ⟨7, 43891, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26054. -/
noncomputable def v26054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 27 ⟨7, 43891, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26055. -/
noncomputable def v26055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 28 ⟨7, 43891, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26056. -/
noncomputable def v26056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 29 ⟨7, 43891, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26057. -/
noncomputable def v26057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 30 ⟨7, 43891, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26058. -/
noncomputable def v26058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 31 ⟨7, 43891, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26059. -/
noncomputable def v26059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 32 ⟨7, 43891, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26060. -/
noncomputable def v26060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43891 group7_43891_valid 33 ⟨7, 43891, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 43892. -/
noncomputable def group7Mask43892 : List PatternKey := [⟨7, 43892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 43892, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43892, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892,
    2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 2, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 4, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43892, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 43892, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 43892, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43892, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892,
    5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 5, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 5, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43892, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43892, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 6, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 43892, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43892, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892,
    8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 8, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 9, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43892, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 9, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43892, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 43892, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 43892, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_43892_valid : ∀ k ∈ group7Mask43892, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (43892 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 26061. -/
noncomputable def v26061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 0 ⟨7, 43892, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26062. -/
noncomputable def v26062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 1 ⟨7, 43892, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26063. -/
noncomputable def v26063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 2 ⟨7, 43892, 2, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26064. -/
noncomputable def v26064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 3 ⟨7, 43892, 2, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26065. -/
noncomputable def v26065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 4 ⟨7, 43892, 2, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26066. -/
noncomputable def v26066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 5 ⟨7, 43892, 2, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26067. -/
noncomputable def v26067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 6 ⟨7, 43892, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26068. -/
noncomputable def v26068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 7 ⟨7, 43892, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26069. -/
noncomputable def v26069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 8 ⟨7, 43892, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26070. -/
noncomputable def v26070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 9 ⟨7, 43892, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26071. -/
noncomputable def v26071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 10 ⟨7, 43892, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26072. -/
noncomputable def v26072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 11 ⟨7, 43892, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26073. -/
noncomputable def v26073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 12 ⟨7, 43892, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26074. -/
noncomputable def v26074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 13 ⟨7, 43892, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26075. -/
noncomputable def v26075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 14 ⟨7, 43892, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26076. -/
noncomputable def v26076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 15 ⟨7, 43892, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26077. -/
noncomputable def v26077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 16 ⟨7, 43892, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26078. -/
noncomputable def v26078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 17 ⟨7, 43892, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26079. -/
noncomputable def v26079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 18 ⟨7, 43892, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26080. -/
noncomputable def v26080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 19 ⟨7, 43892, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26081. -/
noncomputable def v26081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 20 ⟨7, 43892, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26082. -/
noncomputable def v26082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 21 ⟨7, 43892, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26083. -/
noncomputable def v26083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 22 ⟨7, 43892, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26084. -/
noncomputable def v26084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 23 ⟨7, 43892, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26085. -/
noncomputable def v26085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 24 ⟨7, 43892, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26086. -/
noncomputable def v26086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 25 ⟨7, 43892, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26087. -/
noncomputable def v26087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 26 ⟨7, 43892, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26088. -/
noncomputable def v26088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 27 ⟨7, 43892, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26089. -/
noncomputable def v26089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 28 ⟨7, 43892, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26090. -/
noncomputable def v26090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 29 ⟨7, 43892, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26091. -/
noncomputable def v26091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 30 ⟨7, 43892, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26092. -/
noncomputable def v26092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 31 ⟨7, 43892, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26093. -/
noncomputable def v26093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 32 ⟨7, 43892, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26094. -/
noncomputable def v26094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 33 ⟨7, 43892, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26095. -/
noncomputable def v26095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 34 ⟨7, 43892, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26096. -/
noncomputable def v26096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 35 ⟨7, 43892, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26097. -/
noncomputable def v26097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 36 ⟨7, 43892, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26098. -/
noncomputable def v26098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 37 ⟨7, 43892, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26099. -/
noncomputable def v26099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 38 ⟨7, 43892, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26100. -/
noncomputable def v26100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 39 ⟨7, 43892, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26101. -/
noncomputable def v26101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 40 ⟨7, 43892, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26102. -/
noncomputable def v26102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 41 ⟨7, 43892, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26103. -/
noncomputable def v26103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 42 ⟨7, 43892, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26104. -/
noncomputable def v26104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 43 ⟨7, 43892, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26105. -/
noncomputable def v26105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43892 group7_43892_valid 44 ⟨7, 43892, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 43893. -/
noncomputable def group7Mask43893 : List PatternKey := [⟨7, 43893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 43893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893,
    0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 0, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 0, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 2, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 43893, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43893, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893,
    2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 4, 5,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 4, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43893, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43893, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 4, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 43893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43893, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893,
    5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 5, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 6, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43893, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 6, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 43893, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43893, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893,
    8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 9, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 9, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 11, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43893, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 13, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 43893, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩]
theorem group7_43893_valid : ∀ k ∈ group7Mask43893, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (43893 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 26106. -/
noncomputable def v26106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 0 ⟨7, 43893, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26107. -/
noncomputable def v26107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 1 ⟨7, 43893, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26108. -/
noncomputable def v26108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 2 ⟨7, 43893, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26109. -/
noncomputable def v26109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 3 ⟨7, 43893, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26110. -/
noncomputable def v26110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 4 ⟨7, 43893, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26111. -/
noncomputable def v26111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 5 ⟨7, 43893, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26112. -/
noncomputable def v26112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 6 ⟨7, 43893, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26113. -/
noncomputable def v26113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 7 ⟨7, 43893, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26114. -/
noncomputable def v26114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 8 ⟨7, 43893, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26115. -/
noncomputable def v26115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 9 ⟨7, 43893, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26116. -/
noncomputable def v26116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 10 ⟨7, 43893, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26117. -/
noncomputable def v26117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 11 ⟨7, 43893, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26118. -/
noncomputable def v26118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 12 ⟨7, 43893, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26119. -/
noncomputable def v26119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 13 ⟨7, 43893, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26120. -/
noncomputable def v26120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 14 ⟨7, 43893, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26121. -/
noncomputable def v26121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 15 ⟨7, 43893, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26122. -/
noncomputable def v26122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 16 ⟨7, 43893, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26123. -/
noncomputable def v26123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 17 ⟨7, 43893, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26124. -/
noncomputable def v26124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 18 ⟨7, 43893, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26125. -/
noncomputable def v26125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 19 ⟨7, 43893, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26126. -/
noncomputable def v26126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 20 ⟨7, 43893, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26127. -/
noncomputable def v26127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 21 ⟨7, 43893, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26128. -/
noncomputable def v26128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 22 ⟨7, 43893, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26129. -/
noncomputable def v26129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 23 ⟨7, 43893, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26130. -/
noncomputable def v26130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 24 ⟨7, 43893, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26131. -/
noncomputable def v26131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 25 ⟨7, 43893, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26132. -/
noncomputable def v26132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 26 ⟨7, 43893, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26133. -/
noncomputable def v26133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 27 ⟨7, 43893, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26134. -/
noncomputable def v26134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 28 ⟨7, 43893, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26135. -/
noncomputable def v26135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 29 ⟨7, 43893, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26136. -/
noncomputable def v26136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 30 ⟨7, 43893, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26137. -/
noncomputable def v26137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 31 ⟨7, 43893, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26138. -/
noncomputable def v26138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 32 ⟨7, 43893, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26139. -/
noncomputable def v26139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 33 ⟨7, 43893, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26140. -/
noncomputable def v26140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 34 ⟨7, 43893, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26141. -/
noncomputable def v26141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 35 ⟨7, 43893, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26142. -/
noncomputable def v26142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 36 ⟨7, 43893, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26143. -/
noncomputable def v26143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 37 ⟨7, 43893, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26144. -/
noncomputable def v26144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 38 ⟨7, 43893, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26145. -/
noncomputable def v26145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 39 ⟨7, 43893, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26146. -/
noncomputable def v26146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 40 ⟨7, 43893, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26147. -/
noncomputable def v26147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 41 ⟨7, 43893, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26148. -/
noncomputable def v26148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 42 ⟨7, 43893, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26149. -/
noncomputable def v26149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 43 ⟨7, 43893, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26150. -/
noncomputable def v26150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 44 ⟨7, 43893, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26151. -/
noncomputable def v26151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 45 ⟨7, 43893, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26152. -/
noncomputable def v26152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 46 ⟨7, 43893, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26153. -/
noncomputable def v26153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 47 ⟨7, 43893, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26154. -/
noncomputable def v26154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 48 ⟨7, 43893, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26155. -/
noncomputable def v26155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 49 ⟨7, 43893, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26156. -/
noncomputable def v26156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 50 ⟨7, 43893, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26157. -/
noncomputable def v26157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 51 ⟨7, 43893, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26158. -/
noncomputable def v26158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 52 ⟨7, 43893, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26159. -/
noncomputable def v26159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 53 ⟨7, 43893, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26160. -/
noncomputable def v26160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43893 group7_43893_valid 54 ⟨7, 43893, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 43894. -/
noncomputable def group7Mask43894 : List PatternKey := [⟨7, 43894, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 43894, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894,
    1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 1, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 1, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43894, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 2, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 43894, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43894, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894,
    2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 4, 5,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 4, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43894, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43894, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 4, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 43894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43894, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894,
    5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 5, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 6, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43894, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43894, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 6, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 43894, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43894, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894,
    8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 9, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 9, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 11, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43894, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 13, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 43894, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩]
theorem group7_43894_valid : ∀ k ∈ group7Mask43894, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (43894 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 26161. -/
noncomputable def v26161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 0 ⟨7, 43894, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26162. -/
noncomputable def v26162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 1 ⟨7, 43894, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26163. -/
noncomputable def v26163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 2 ⟨7, 43894, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26164. -/
noncomputable def v26164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 3 ⟨7, 43894, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26165. -/
noncomputable def v26165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 4 ⟨7, 43894, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26166. -/
noncomputable def v26166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 5 ⟨7, 43894, 1, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26167. -/
noncomputable def v26167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 6 ⟨7, 43894, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26168. -/
noncomputable def v26168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 7 ⟨7, 43894, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26169. -/
noncomputable def v26169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 8 ⟨7, 43894, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26170. -/
noncomputable def v26170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 9 ⟨7, 43894, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26171. -/
noncomputable def v26171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 10 ⟨7, 43894, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26172. -/
noncomputable def v26172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 11 ⟨7, 43894, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26173. -/
noncomputable def v26173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 12 ⟨7, 43894, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26174. -/
noncomputable def v26174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 13 ⟨7, 43894, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26175. -/
noncomputable def v26175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 14 ⟨7, 43894, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26176. -/
noncomputable def v26176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 15 ⟨7, 43894, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26177. -/
noncomputable def v26177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 16 ⟨7, 43894, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26178. -/
noncomputable def v26178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 17 ⟨7, 43894, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26179. -/
noncomputable def v26179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 18 ⟨7, 43894, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26180. -/
noncomputable def v26180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 19 ⟨7, 43894, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26181. -/
noncomputable def v26181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 20 ⟨7, 43894, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26182. -/
noncomputable def v26182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 21 ⟨7, 43894, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26183. -/
noncomputable def v26183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 22 ⟨7, 43894, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26184. -/
noncomputable def v26184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 23 ⟨7, 43894, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26185. -/
noncomputable def v26185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 24 ⟨7, 43894, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26186. -/
noncomputable def v26186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 25 ⟨7, 43894, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26187. -/
noncomputable def v26187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 26 ⟨7, 43894, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26188. -/
noncomputable def v26188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 27 ⟨7, 43894, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26189. -/
noncomputable def v26189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 28 ⟨7, 43894, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26190. -/
noncomputable def v26190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 29 ⟨7, 43894, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26191. -/
noncomputable def v26191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 30 ⟨7, 43894, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26192. -/
noncomputable def v26192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 31 ⟨7, 43894, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26193. -/
noncomputable def v26193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 32 ⟨7, 43894, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26194. -/
noncomputable def v26194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 33 ⟨7, 43894, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26195. -/
noncomputable def v26195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 34 ⟨7, 43894, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26196. -/
noncomputable def v26196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 35 ⟨7, 43894, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26197. -/
noncomputable def v26197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 36 ⟨7, 43894, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26198. -/
noncomputable def v26198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 37 ⟨7, 43894, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26199. -/
noncomputable def v26199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 38 ⟨7, 43894, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26200. -/
noncomputable def v26200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 39 ⟨7, 43894, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26201. -/
noncomputable def v26201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 40 ⟨7, 43894, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26202. -/
noncomputable def v26202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 41 ⟨7, 43894, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26203. -/
noncomputable def v26203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 42 ⟨7, 43894, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26204. -/
noncomputable def v26204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 43 ⟨7, 43894, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26205. -/
noncomputable def v26205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 44 ⟨7, 43894, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26206. -/
noncomputable def v26206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 45 ⟨7, 43894, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26207. -/
noncomputable def v26207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 46 ⟨7, 43894, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26208. -/
noncomputable def v26208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 47 ⟨7, 43894, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26209. -/
noncomputable def v26209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 48 ⟨7, 43894, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26210. -/
noncomputable def v26210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 49 ⟨7, 43894, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26211. -/
noncomputable def v26211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 50 ⟨7, 43894, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26212. -/
noncomputable def v26212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 51 ⟨7, 43894, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26213. -/
noncomputable def v26213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 52 ⟨7, 43894, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26214. -/
noncomputable def v26214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 53 ⟨7, 43894, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26215. -/
noncomputable def v26215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43894 group7_43894_valid 54 ⟨7, 43894, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 43895. -/
noncomputable def group7Mask43895 : List PatternKey := [⟨7, 43895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 43895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43895, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895,
    0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 0, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 0, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43895, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43895, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 1, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 43895, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43895, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895,
    1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 1, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 2, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43895, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 43895, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 43895, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43895, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895,
    4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 4, 8, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 4, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43895, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 5, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 43895, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43895, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895,
    5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 6, 8,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 6, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43895, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43895, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 8, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 43895, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43895, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895,
    9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 9, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 11, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 13, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43895, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩]
theorem group7_43895_valid : ∀ k ∈ group7Mask43895, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (43895 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 26216. -/
noncomputable def v26216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 0 ⟨7, 43895, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26217. -/
noncomputable def v26217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 1 ⟨7, 43895, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26218. -/
noncomputable def v26218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 2 ⟨7, 43895, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26219. -/
noncomputable def v26219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 3 ⟨7, 43895, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26220. -/
noncomputable def v26220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 4 ⟨7, 43895, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26221. -/
noncomputable def v26221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 5 ⟨7, 43895, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26222. -/
noncomputable def v26222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 6 ⟨7, 43895, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26223. -/
noncomputable def v26223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 7 ⟨7, 43895, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26224. -/
noncomputable def v26224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 8 ⟨7, 43895, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26225. -/
noncomputable def v26225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 9 ⟨7, 43895, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26226. -/
noncomputable def v26226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 10 ⟨7, 43895, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26227. -/
noncomputable def v26227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 11 ⟨7, 43895, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26228. -/
noncomputable def v26228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 12 ⟨7, 43895, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26229. -/
noncomputable def v26229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 13 ⟨7, 43895, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26230. -/
noncomputable def v26230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 14 ⟨7, 43895, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26231. -/
noncomputable def v26231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 15 ⟨7, 43895, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26232. -/
noncomputable def v26232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 16 ⟨7, 43895, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26233. -/
noncomputable def v26233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 17 ⟨7, 43895, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26234. -/
noncomputable def v26234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 18 ⟨7, 43895, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26235. -/
noncomputable def v26235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 19 ⟨7, 43895, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26236. -/
noncomputable def v26236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 20 ⟨7, 43895, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26237. -/
noncomputable def v26237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 21 ⟨7, 43895, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26238. -/
noncomputable def v26238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 22 ⟨7, 43895, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26239. -/
noncomputable def v26239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 23 ⟨7, 43895, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26240. -/
noncomputable def v26240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 24 ⟨7, 43895, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26241. -/
noncomputable def v26241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 25 ⟨7, 43895, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26242. -/
noncomputable def v26242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 26 ⟨7, 43895, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26243. -/
noncomputable def v26243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 27 ⟨7, 43895, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26244. -/
noncomputable def v26244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 28 ⟨7, 43895, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26245. -/
noncomputable def v26245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 29 ⟨7, 43895, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26246. -/
noncomputable def v26246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 30 ⟨7, 43895, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26247. -/
noncomputable def v26247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 31 ⟨7, 43895, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26248. -/
noncomputable def v26248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 32 ⟨7, 43895, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26249. -/
noncomputable def v26249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 33 ⟨7, 43895, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26250. -/
noncomputable def v26250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 34 ⟨7, 43895, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26251. -/
noncomputable def v26251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 35 ⟨7, 43895, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26252. -/
noncomputable def v26252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 36 ⟨7, 43895, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26253. -/
noncomputable def v26253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 37 ⟨7, 43895, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26254. -/
noncomputable def v26254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 38 ⟨7, 43895, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26255. -/
noncomputable def v26255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 39 ⟨7, 43895, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26256. -/
noncomputable def v26256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 40 ⟨7, 43895, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26257. -/
noncomputable def v26257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 41 ⟨7, 43895, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26258. -/
noncomputable def v26258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 42 ⟨7, 43895, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26259. -/
noncomputable def v26259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 43 ⟨7, 43895, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26260. -/
noncomputable def v26260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 44 ⟨7, 43895, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26261. -/
noncomputable def v26261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 45 ⟨7, 43895, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26262. -/
noncomputable def v26262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 46 ⟨7, 43895, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26263. -/
noncomputable def v26263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 47 ⟨7, 43895, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26264. -/
noncomputable def v26264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 48 ⟨7, 43895, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26265. -/
noncomputable def v26265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 49 ⟨7, 43895, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26266. -/
noncomputable def v26266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 50 ⟨7, 43895, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26267. -/
noncomputable def v26267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 51 ⟨7, 43895, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26268. -/
noncomputable def v26268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 52 ⟨7, 43895, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26269. -/
noncomputable def v26269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 53 ⟨7, 43895, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26270. -/
noncomputable def v26270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 54 ⟨7, 43895, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26271. -/
noncomputable def v26271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 55 ⟨7, 43895, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26272. -/
noncomputable def v26272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 56 ⟨7, 43895, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26273. -/
noncomputable def v26273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 57 ⟨7, 43895, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26274. -/
noncomputable def v26274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 58 ⟨7, 43895, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26275. -/
noncomputable def v26275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 59 ⟨7, 43895, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26276. -/
noncomputable def v26276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 60 ⟨7, 43895, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26277. -/
noncomputable def v26277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 61 ⟨7, 43895, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26278. -/
noncomputable def v26278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 62 ⟨7, 43895, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26279. -/
noncomputable def v26279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 63 ⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26280. -/
noncomputable def v26280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 64 ⟨7, 43895, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26281. -/
noncomputable def v26281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43895 group7_43895_valid 65 ⟨7, 43895, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 43900. -/
noncomputable def group7Mask43900 : List PatternKey := [⟨7, 43900, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 43900, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43900, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900,
    2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 2, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 2, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43900, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 4, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 43900, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43900, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900,
    5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 5, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 6, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43900, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43900, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 8, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 43900, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43900, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900,
    9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 15,
    15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_43900_valid : ∀ k ∈ group7Mask43900, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (43900 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 26282. -/
noncomputable def v26282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 0 ⟨7, 43900, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26283. -/
noncomputable def v26283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 1 ⟨7, 43900, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26284. -/
noncomputable def v26284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 2 ⟨7, 43900, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26285. -/
noncomputable def v26285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 3 ⟨7, 43900, 2, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26286. -/
noncomputable def v26286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 4 ⟨7, 43900, 2, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26287. -/
noncomputable def v26287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 5 ⟨7, 43900, 2, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26288. -/
noncomputable def v26288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 6 ⟨7, 43900, 2, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26289. -/
noncomputable def v26289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 7 ⟨7, 43900, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26290. -/
noncomputable def v26290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 8 ⟨7, 43900, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26291. -/
noncomputable def v26291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 9 ⟨7, 43900, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26292. -/
noncomputable def v26292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 10 ⟨7, 43900, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26293. -/
noncomputable def v26293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 11 ⟨7, 43900, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26294. -/
noncomputable def v26294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 12 ⟨7, 43900, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26295. -/
noncomputable def v26295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 13 ⟨7, 43900, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26296. -/
noncomputable def v26296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 14 ⟨7, 43900, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26297. -/
noncomputable def v26297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 15 ⟨7, 43900, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26298. -/
noncomputable def v26298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 16 ⟨7, 43900, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26299. -/
noncomputable def v26299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 17 ⟨7, 43900, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26300. -/
noncomputable def v26300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 18 ⟨7, 43900, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26301. -/
noncomputable def v26301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 19 ⟨7, 43900, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26302. -/
noncomputable def v26302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 20 ⟨7, 43900, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26303. -/
noncomputable def v26303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 21 ⟨7, 43900, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26304. -/
noncomputable def v26304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 22 ⟨7, 43900, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26305. -/
noncomputable def v26305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 23 ⟨7, 43900, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26306. -/
noncomputable def v26306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 24 ⟨7, 43900, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26307. -/
noncomputable def v26307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 25 ⟨7, 43900, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26308. -/
noncomputable def v26308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 26 ⟨7, 43900, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26309. -/
noncomputable def v26309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 27 ⟨7, 43900, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26310. -/
noncomputable def v26310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 28 ⟨7, 43900, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26311. -/
noncomputable def v26311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 29 ⟨7, 43900, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26312. -/
noncomputable def v26312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 30 ⟨7, 43900, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26313. -/
noncomputable def v26313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 31 ⟨7, 43900, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26314. -/
noncomputable def v26314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 32 ⟨7, 43900, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26315. -/
noncomputable def v26315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43900 group7_43900_valid 33 ⟨7, 43900, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 43901. -/
noncomputable def group7Mask43901 : List PatternKey := [⟨7, 43901, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 43901, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43901, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901,
    0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 0, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 0, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43901, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43901, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 2, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 43901, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43901, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901,
    2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 2, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 3, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43901, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 43901, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 43901, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43901, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901,
    4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 4, 8, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 4, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43901, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43901, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 5, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 43901, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43901, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901,
    5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 6, 8,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 6, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43901, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43901, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 8, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 43901, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43901, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901,
    9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 9, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 11, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 13, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43901, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩]
theorem group7_43901_valid : ∀ k ∈ group7Mask43901, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (43901 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 26316. -/
noncomputable def v26316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 0 ⟨7, 43901, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26317. -/
noncomputable def v26317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 1 ⟨7, 43901, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26318. -/
noncomputable def v26318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 2 ⟨7, 43901, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26319. -/
noncomputable def v26319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 3 ⟨7, 43901, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26320. -/
noncomputable def v26320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 4 ⟨7, 43901, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26321. -/
noncomputable def v26321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 5 ⟨7, 43901, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26322. -/
noncomputable def v26322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 6 ⟨7, 43901, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26323. -/
noncomputable def v26323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 7 ⟨7, 43901, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26324. -/
noncomputable def v26324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 8 ⟨7, 43901, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26325. -/
noncomputable def v26325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 9 ⟨7, 43901, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26326. -/
noncomputable def v26326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 10 ⟨7, 43901, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26327. -/
noncomputable def v26327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 11 ⟨7, 43901, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26328. -/
noncomputable def v26328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 12 ⟨7, 43901, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26329. -/
noncomputable def v26329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 13 ⟨7, 43901, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26330. -/
noncomputable def v26330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 14 ⟨7, 43901, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26331. -/
noncomputable def v26331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 15 ⟨7, 43901, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26332. -/
noncomputable def v26332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 16 ⟨7, 43901, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26333. -/
noncomputable def v26333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 17 ⟨7, 43901, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26334. -/
noncomputable def v26334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 18 ⟨7, 43901, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26335. -/
noncomputable def v26335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 19 ⟨7, 43901, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26336. -/
noncomputable def v26336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 20 ⟨7, 43901, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26337. -/
noncomputable def v26337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 21 ⟨7, 43901, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26338. -/
noncomputable def v26338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 22 ⟨7, 43901, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26339. -/
noncomputable def v26339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 23 ⟨7, 43901, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26340. -/
noncomputable def v26340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 24 ⟨7, 43901, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26341. -/
noncomputable def v26341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 25 ⟨7, 43901, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26342. -/
noncomputable def v26342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 26 ⟨7, 43901, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26343. -/
noncomputable def v26343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 27 ⟨7, 43901, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26344. -/
noncomputable def v26344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 28 ⟨7, 43901, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26345. -/
noncomputable def v26345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 29 ⟨7, 43901, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26346. -/
noncomputable def v26346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 30 ⟨7, 43901, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26347. -/
noncomputable def v26347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 31 ⟨7, 43901, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26348. -/
noncomputable def v26348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 32 ⟨7, 43901, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26349. -/
noncomputable def v26349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 33 ⟨7, 43901, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26350. -/
noncomputable def v26350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 34 ⟨7, 43901, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26351. -/
noncomputable def v26351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 35 ⟨7, 43901, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26352. -/
noncomputable def v26352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 36 ⟨7, 43901, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26353. -/
noncomputable def v26353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 37 ⟨7, 43901, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26354. -/
noncomputable def v26354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 38 ⟨7, 43901, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26355. -/
noncomputable def v26355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 39 ⟨7, 43901, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26356. -/
noncomputable def v26356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 40 ⟨7, 43901, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26357. -/
noncomputable def v26357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 41 ⟨7, 43901, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26358. -/
noncomputable def v26358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 42 ⟨7, 43901, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26359. -/
noncomputable def v26359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 43 ⟨7, 43901, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26360. -/
noncomputable def v26360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 44 ⟨7, 43901, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26361. -/
noncomputable def v26361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 45 ⟨7, 43901, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26362. -/
noncomputable def v26362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 46 ⟨7, 43901, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26363. -/
noncomputable def v26363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 47 ⟨7, 43901, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26364. -/
noncomputable def v26364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 48 ⟨7, 43901, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26365. -/
noncomputable def v26365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 49 ⟨7, 43901, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26366. -/
noncomputable def v26366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 50 ⟨7, 43901, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26367. -/
noncomputable def v26367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 51 ⟨7, 43901, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26368. -/
noncomputable def v26368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 52 ⟨7, 43901, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26369. -/
noncomputable def v26369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 53 ⟨7, 43901, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26370. -/
noncomputable def v26370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 54 ⟨7, 43901, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26371. -/
noncomputable def v26371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 55 ⟨7, 43901, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26372. -/
noncomputable def v26372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 56 ⟨7, 43901, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26373. -/
noncomputable def v26373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 57 ⟨7, 43901, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26374. -/
noncomputable def v26374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 58 ⟨7, 43901, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26375. -/
noncomputable def v26375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 59 ⟨7, 43901, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26376. -/
noncomputable def v26376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 60 ⟨7, 43901, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26377. -/
noncomputable def v26377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 61 ⟨7, 43901, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26378. -/
noncomputable def v26378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 62 ⟨7, 43901, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26379. -/
noncomputable def v26379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 63 ⟨7, 43901, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26380. -/
noncomputable def v26380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 64 ⟨7, 43901, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26381. -/
noncomputable def v26381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43901 group7_43901_valid 65 ⟨7, 43901, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 43903. -/
noncomputable def group7Mask43903 : List PatternKey := [⟨7, 43903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 43903, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43903, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903,
    0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 0, 8, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 0, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43903, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43903, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 43903, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43903, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903,
    2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 2, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 4, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43903, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 43903, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 43903, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43903, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903,
    5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 6, 6,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 6, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43903, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43903, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 8, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 43903, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 43903, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43903, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_43903_valid : ∀ k ∈ group7Mask43903, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (43903 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 26382. -/
noncomputable def v26382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 0 ⟨7, 43903, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26383. -/
noncomputable def v26383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 1 ⟨7, 43903, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26384. -/
noncomputable def v26384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 2 ⟨7, 43903, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26385. -/
noncomputable def v26385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 3 ⟨7, 43903, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26386. -/
noncomputable def v26386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 4 ⟨7, 43903, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26387. -/
noncomputable def v26387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 5 ⟨7, 43903, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26388. -/
noncomputable def v26388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 6 ⟨7, 43903, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26389. -/
noncomputable def v26389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 7 ⟨7, 43903, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26390. -/
noncomputable def v26390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 8 ⟨7, 43903, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26391. -/
noncomputable def v26391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 9 ⟨7, 43903, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26392. -/
noncomputable def v26392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 10 ⟨7, 43903, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26393. -/
noncomputable def v26393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 11 ⟨7, 43903, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26394. -/
noncomputable def v26394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 12 ⟨7, 43903, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26395. -/
noncomputable def v26395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 13 ⟨7, 43903, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26396. -/
noncomputable def v26396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 14 ⟨7, 43903, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26397. -/
noncomputable def v26397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 15 ⟨7, 43903, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26398. -/
noncomputable def v26398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 16 ⟨7, 43903, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26399. -/
noncomputable def v26399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 17 ⟨7, 43903, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26400. -/
noncomputable def v26400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 18 ⟨7, 43903, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26401. -/
noncomputable def v26401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 19 ⟨7, 43903, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26402. -/
noncomputable def v26402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 20 ⟨7, 43903, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26403. -/
noncomputable def v26403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 21 ⟨7, 43903, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26404. -/
noncomputable def v26404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 22 ⟨7, 43903, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26405. -/
noncomputable def v26405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 23 ⟨7, 43903, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26406. -/
noncomputable def v26406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 24 ⟨7, 43903, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26407. -/
noncomputable def v26407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 25 ⟨7, 43903, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26408. -/
noncomputable def v26408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 26 ⟨7, 43903, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26409. -/
noncomputable def v26409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 27 ⟨7, 43903, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26410. -/
noncomputable def v26410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 28 ⟨7, 43903, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26411. -/
noncomputable def v26411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 29 ⟨7, 43903, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26412. -/
noncomputable def v26412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 30 ⟨7, 43903, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26413. -/
noncomputable def v26413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 31 ⟨7, 43903, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26414. -/
noncomputable def v26414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 32 ⟨7, 43903, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26415. -/
noncomputable def v26415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 33 ⟨7, 43903, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26416. -/
noncomputable def v26416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 34 ⟨7, 43903, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26417. -/
noncomputable def v26417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 35 ⟨7, 43903, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26418. -/
noncomputable def v26418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 36 ⟨7, 43903, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26419. -/
noncomputable def v26419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 37 ⟨7, 43903, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26420. -/
noncomputable def v26420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 38 ⟨7, 43903, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26421. -/
noncomputable def v26421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 39 ⟨7, 43903, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26422. -/
noncomputable def v26422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 40 ⟨7, 43903, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26423. -/
noncomputable def v26423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 41 ⟨7, 43903, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26424. -/
noncomputable def v26424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 42 ⟨7, 43903, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26425. -/
noncomputable def v26425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 43 ⟨7, 43903, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26426. -/
noncomputable def v26426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 44 ⟨7, 43903, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26427. -/
noncomputable def v26427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43903 group7_43903_valid 45 ⟨7, 43903, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44006. -/
noncomputable def group7Mask44006 : List PatternKey := [⟨7, 44006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44006, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44006, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006,
    1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006, 1, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006, 1, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44006, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006, 5, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 44006, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44006, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006,
    6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006, 6, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006, 8, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44006, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44006, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006, 8, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44006, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 44006, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_44006_valid : ∀ k ∈ group7Mask44006, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44006 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 26428. -/
noncomputable def v26428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44006 group7_44006_valid 0 ⟨7, 44006, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26429. -/
noncomputable def v26429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44006 group7_44006_valid 1 ⟨7, 44006, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26430. -/
noncomputable def v26430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44006 group7_44006_valid 2 ⟨7, 44006, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26431. -/
noncomputable def v26431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44006 group7_44006_valid 3 ⟨7, 44006, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26432. -/
noncomputable def v26432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44006 group7_44006_valid 4 ⟨7, 44006, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26433. -/
noncomputable def v26433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44006 group7_44006_valid 5 ⟨7, 44006, 1, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26434. -/
noncomputable def v26434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44006 group7_44006_valid 6 ⟨7, 44006, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26435. -/
noncomputable def v26435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44006 group7_44006_valid 7 ⟨7, 44006, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26436. -/
noncomputable def v26436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44006 group7_44006_valid 8 ⟨7, 44006, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26437. -/
noncomputable def v26437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44006 group7_44006_valid 9 ⟨7, 44006, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26438. -/
noncomputable def v26438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44006 group7_44006_valid 10 ⟨7, 44006, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26439. -/
noncomputable def v26439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44006 group7_44006_valid 11 ⟨7, 44006, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26440. -/
noncomputable def v26440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44006 group7_44006_valid 12 ⟨7, 44006, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26441. -/
noncomputable def v26441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44006 group7_44006_valid 13 ⟨7, 44006, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26442. -/
noncomputable def v26442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44006 group7_44006_valid 14 ⟨7, 44006, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26443. -/
noncomputable def v26443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44006 group7_44006_valid 15 ⟨7, 44006, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26444. -/
noncomputable def v26444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44006 group7_44006_valid 16 ⟨7, 44006, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26445. -/
noncomputable def v26445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44006 group7_44006_valid 17 ⟨7, 44006, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26446. -/
noncomputable def v26446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44006 group7_44006_valid 18 ⟨7, 44006, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26447. -/
noncomputable def v26447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44006 group7_44006_valid 19 ⟨7, 44006, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26448. -/
noncomputable def v26448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44006 group7_44006_valid 20 ⟨7, 44006, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26449. -/
noncomputable def v26449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44006 group7_44006_valid 21 ⟨7, 44006, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26450. -/
noncomputable def v26450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44006 group7_44006_valid 22 ⟨7, 44006, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26451. -/
noncomputable def v26451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44006 group7_44006_valid 23 ⟨7, 44006, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26452. -/
noncomputable def v26452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44006 group7_44006_valid 24 ⟨7, 44006, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26453. -/
noncomputable def v26453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44006 group7_44006_valid 25 ⟨7, 44006, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26454. -/
noncomputable def v26454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44006 group7_44006_valid 26 ⟨7, 44006, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26455. -/
noncomputable def v26455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44006 group7_44006_valid 27 ⟨7, 44006, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26456. -/
noncomputable def v26456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44006 group7_44006_valid 28 ⟨7, 44006, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26457. -/
noncomputable def v26457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44006 group7_44006_valid 29 ⟨7, 44006, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26458. -/
noncomputable def v26458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44006 group7_44006_valid 30 ⟨7, 44006, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44007. -/
noncomputable def group7Mask44007 : List PatternKey := [⟨7, 44007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44007, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44007, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44007, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44007,
    0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44007, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44007, 1, 1,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44007, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44007, 1, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44007, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44007, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44007, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44007, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 44007, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44007, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44007, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44007,
    5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44007, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44007, 5, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44007, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44007, 6, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44007, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44007, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44007, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44007, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 44007, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44007, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44007, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44007, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44007,
    8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44007, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44007, 8, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44007, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44007, 11, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44007, 13, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩]
theorem group7_44007_valid : ∀ k ∈ group7Mask44007, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44007 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 26459. -/
noncomputable def v26459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 0 ⟨7, 44007, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26460. -/
noncomputable def v26460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 1 ⟨7, 44007, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26461. -/
noncomputable def v26461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 2 ⟨7, 44007, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26462. -/
noncomputable def v26462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 3 ⟨7, 44007, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26463. -/
noncomputable def v26463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 4 ⟨7, 44007, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26464. -/
noncomputable def v26464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 5 ⟨7, 44007, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26465. -/
noncomputable def v26465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 6 ⟨7, 44007, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26466. -/
noncomputable def v26466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 7 ⟨7, 44007, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26467. -/
noncomputable def v26467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 8 ⟨7, 44007, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26468. -/
noncomputable def v26468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 9 ⟨7, 44007, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26469. -/
noncomputable def v26469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 10 ⟨7, 44007, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26470. -/
noncomputable def v26470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 11 ⟨7, 44007, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26471. -/
noncomputable def v26471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 12 ⟨7, 44007, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26472. -/
noncomputable def v26472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 13 ⟨7, 44007, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26473. -/
noncomputable def v26473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 14 ⟨7, 44007, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26474. -/
noncomputable def v26474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 15 ⟨7, 44007, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26475. -/
noncomputable def v26475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 16 ⟨7, 44007, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26476. -/
noncomputable def v26476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 17 ⟨7, 44007, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26477. -/
noncomputable def v26477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 18 ⟨7, 44007, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26478. -/
noncomputable def v26478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 19 ⟨7, 44007, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26479. -/
noncomputable def v26479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 20 ⟨7, 44007, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26480. -/
noncomputable def v26480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 21 ⟨7, 44007, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26481. -/
noncomputable def v26481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 22 ⟨7, 44007, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26482. -/
noncomputable def v26482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 23 ⟨7, 44007, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26483. -/
noncomputable def v26483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 24 ⟨7, 44007, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26484. -/
noncomputable def v26484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 25 ⟨7, 44007, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26485. -/
noncomputable def v26485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 26 ⟨7, 44007, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26486. -/
noncomputable def v26486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 27 ⟨7, 44007, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26487. -/
noncomputable def v26487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 28 ⟨7, 44007, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26488. -/
noncomputable def v26488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 29 ⟨7, 44007, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26489. -/
noncomputable def v26489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 30 ⟨7, 44007, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26490. -/
noncomputable def v26490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 31 ⟨7, 44007, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26491. -/
noncomputable def v26491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 32 ⟨7, 44007, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26492. -/
noncomputable def v26492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 33 ⟨7, 44007, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26493. -/
noncomputable def v26493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 34 ⟨7, 44007, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26494. -/
noncomputable def v26494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 35 ⟨7, 44007, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26495. -/
noncomputable def v26495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 36 ⟨7, 44007, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26496. -/
noncomputable def v26496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44007 group7_44007_valid 37 ⟨7, 44007, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44008. -/
noncomputable def group7Mask44008 : List PatternKey := [⟨7, 44008, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44008, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44008, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008,
    3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 3, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 5, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44008, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44008, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 44008, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44008, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008,
    6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 6, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 6, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44008, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44008, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 7, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44008, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44008, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008,
    8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 8, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 9, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44008, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 9, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44008, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44008, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 44008, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44008, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_44008_valid : ∀ k ∈ group7Mask44008, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44008 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 26497. -/
noncomputable def v26497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 0 ⟨7, 44008, 3, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26498. -/
noncomputable def v26498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 1 ⟨7, 44008, 3, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26499. -/
noncomputable def v26499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 2 ⟨7, 44008, 3, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26500. -/
noncomputable def v26500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 3 ⟨7, 44008, 3, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26501. -/
noncomputable def v26501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 4 ⟨7, 44008, 3, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26502. -/
noncomputable def v26502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 5 ⟨7, 44008, 3, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26503. -/
noncomputable def v26503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 6 ⟨7, 44008, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26504. -/
noncomputable def v26504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 7 ⟨7, 44008, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26505. -/
noncomputable def v26505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 8 ⟨7, 44008, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26506. -/
noncomputable def v26506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 9 ⟨7, 44008, 5, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26507. -/
noncomputable def v26507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 10 ⟨7, 44008, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26508. -/
noncomputable def v26508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 11 ⟨7, 44008, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26509. -/
noncomputable def v26509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 12 ⟨7, 44008, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26510. -/
noncomputable def v26510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 13 ⟨7, 44008, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26511. -/
noncomputable def v26511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 14 ⟨7, 44008, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26512. -/
noncomputable def v26512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 15 ⟨7, 44008, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26513. -/
noncomputable def v26513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 16 ⟨7, 44008, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26514. -/
noncomputable def v26514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 17 ⟨7, 44008, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26515. -/
noncomputable def v26515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 18 ⟨7, 44008, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26516. -/
noncomputable def v26516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 19 ⟨7, 44008, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26517. -/
noncomputable def v26517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 20 ⟨7, 44008, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26518. -/
noncomputable def v26518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 21 ⟨7, 44008, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26519. -/
noncomputable def v26519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 22 ⟨7, 44008, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26520. -/
noncomputable def v26520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 23 ⟨7, 44008, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26521. -/
noncomputable def v26521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 24 ⟨7, 44008, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26522. -/
noncomputable def v26522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 25 ⟨7, 44008, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26523. -/
noncomputable def v26523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 26 ⟨7, 44008, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26524. -/
noncomputable def v26524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 27 ⟨7, 44008, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26525. -/
noncomputable def v26525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 28 ⟨7, 44008, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26526. -/
noncomputable def v26526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 29 ⟨7, 44008, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26527. -/
noncomputable def v26527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 30 ⟨7, 44008, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26528. -/
noncomputable def v26528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 31 ⟨7, 44008, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26529. -/
noncomputable def v26529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 32 ⟨7, 44008, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26530. -/
noncomputable def v26530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 33 ⟨7, 44008, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26531. -/
noncomputable def v26531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 34 ⟨7, 44008, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26532. -/
noncomputable def v26532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 35 ⟨7, 44008, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26533. -/
noncomputable def v26533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 36 ⟨7, 44008, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26534. -/
noncomputable def v26534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 37 ⟨7, 44008, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26535. -/
noncomputable def v26535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 38 ⟨7, 44008, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26536. -/
noncomputable def v26536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 39 ⟨7, 44008, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26537. -/
noncomputable def v26537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 40 ⟨7, 44008, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26538. -/
noncomputable def v26538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 41 ⟨7, 44008, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26539. -/
noncomputable def v26539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 42 ⟨7, 44008, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26540. -/
noncomputable def v26540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 43 ⟨7, 44008, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 26541. -/
noncomputable def v26541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44008 group7_44008_valid 44 ⟨7, 44008, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
end EN.Certificate.SharedKeys
