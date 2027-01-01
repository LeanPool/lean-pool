/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The verified pattern and serialization equality for canonical key entry 01832. -/
noncomputable def v01832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 0 ⟨5, 185, 0, 0, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01833. -/
noncomputable def v01833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 1 ⟨5, 185, 0, 0, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01834. -/
noncomputable def v01834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 2 ⟨5, 185, 0, 0, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01835. -/
noncomputable def v01835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 3 ⟨5, 185, 0, 0, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01836. -/
noncomputable def v01836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 4 ⟨5, 185, 0, 0, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01837. -/
noncomputable def v01837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 5 ⟨5, 185, 0, 0, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01838. -/
noncomputable def v01838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 6 ⟨5, 185, 0, 0, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01839. -/
noncomputable def v01839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 7 ⟨5, 185, 0, 0, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01840. -/
noncomputable def v01840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 8 ⟨5, 185, 0, 0, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01841. -/
noncomputable def v01841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 9 ⟨5, 185, 0, 0, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01842. -/
noncomputable def v01842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 10 ⟨5, 185, 0, 0, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01843. -/
noncomputable def v01843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 11 ⟨5, 185, 0, 0, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01844. -/
noncomputable def v01844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 12 ⟨5, 185, 0, 0, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01845. -/
noncomputable def v01845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 13 ⟨5, 185, 0, 0, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01846. -/
noncomputable def v01846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 14 ⟨5, 185, 0, 0, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01847. -/
noncomputable def v01847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 15 ⟨5, 185, 0, 0, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01848. -/
noncomputable def v01848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 16 ⟨5, 185, 0, 3, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01849. -/
noncomputable def v01849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 17 ⟨5, 185, 0, 3, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01850. -/
noncomputable def v01850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 18 ⟨5, 185, 0, 3, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01851. -/
noncomputable def v01851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 19 ⟨5, 185, 0, 3, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01852. -/
noncomputable def v01852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 20 ⟨5, 185, 0, 3, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01853. -/
noncomputable def v01853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 21 ⟨5, 185, 0, 3, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01854. -/
noncomputable def v01854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 22 ⟨5, 185, 0, 3, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01855. -/
noncomputable def v01855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 23 ⟨5, 185, 0, 3, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01856. -/
noncomputable def v01856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 24 ⟨5, 185, 0, 3, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01857. -/
noncomputable def v01857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 25 ⟨5, 185, 0, 3, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01858. -/
noncomputable def v01858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 26 ⟨5, 185, 0, 3, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01859. -/
noncomputable def v01859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 27 ⟨5, 185, 0, 3, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01860. -/
noncomputable def v01860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 28 ⟨5, 185, 0, 3, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01861. -/
noncomputable def v01861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 29 ⟨5, 185, 0, 3, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01862. -/
noncomputable def v01862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 30 ⟨5, 185, 0, 3, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01863. -/
noncomputable def v01863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 31 ⟨5, 185, 0, 3, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01864. -/
noncomputable def v01864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 32 ⟨5, 185, 0, 4, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01865. -/
noncomputable def v01865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 33 ⟨5, 185, 0, 4, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01866. -/
noncomputable def v01866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 34 ⟨5, 185, 0, 4, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01867. -/
noncomputable def v01867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 35 ⟨5, 185, 0, 4, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01868. -/
noncomputable def v01868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 36 ⟨5, 185, 0, 4, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01869. -/
noncomputable def v01869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 37 ⟨5, 185, 0, 4, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01870. -/
noncomputable def v01870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 38 ⟨5, 185, 0, 4, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01871. -/
noncomputable def v01871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 39 ⟨5, 185, 0, 4, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01872. -/
noncomputable def v01872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 40 ⟨5, 185, 0, 4, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01873. -/
noncomputable def v01873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 41 ⟨5, 185, 0, 4, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01874. -/
noncomputable def v01874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 42 ⟨5, 185, 0, 4, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01875. -/
noncomputable def v01875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 43 ⟨5, 185, 0, 4, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01876. -/
noncomputable def v01876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 44 ⟨5, 185, 0, 4, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01877. -/
noncomputable def v01877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 45 ⟨5, 185, 0, 4, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01878. -/
noncomputable def v01878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 46 ⟨5, 185, 0, 4, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01879. -/
noncomputable def v01879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 47 ⟨5, 185, 0, 4, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01880. -/
noncomputable def v01880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 48 ⟨5, 185, 0, 4, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01881. -/
noncomputable def v01881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 49 ⟨5, 185, 0, 4, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01882. -/
noncomputable def v01882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 50 ⟨5, 185, 0, 4, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01883. -/
noncomputable def v01883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 51 ⟨5, 185, 0, 4, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01884. -/
noncomputable def v01884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 52 ⟨5, 185, 0, 4, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01885. -/
noncomputable def v01885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 53 ⟨5, 185, 0, 7, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01886. -/
noncomputable def v01886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 54 ⟨5, 185, 0, 7, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01887. -/
noncomputable def v01887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 55 ⟨5, 185, 0, 7, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01888. -/
noncomputable def v01888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 56 ⟨5, 185, 0, 7, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01889. -/
noncomputable def v01889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 57 ⟨5, 185, 0, 7, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01890. -/
noncomputable def v01890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 58 ⟨5, 185, 0, 7, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01891. -/
noncomputable def v01891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 59 ⟨5, 185, 0, 7, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01892. -/
noncomputable def v01892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 60 ⟨5, 185, 0, 7, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01893. -/
noncomputable def v01893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 61 ⟨5, 185, 0, 7, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01894. -/
noncomputable def v01894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 62 ⟨5, 185, 0, 7, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01895. -/
noncomputable def v01895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 63 ⟨5, 185, 0, 7, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01896. -/
noncomputable def v01896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 64 ⟨5, 185, 0, 7, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01897. -/
noncomputable def v01897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 65 ⟨5, 185, 0, 7, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01898. -/
noncomputable def v01898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 66 ⟨5, 185, 0, 7, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01899. -/
noncomputable def v01899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 67 ⟨5, 185, 0, 7, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01900. -/
noncomputable def v01900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 68 ⟨5, 185, 0, 7, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01901. -/
noncomputable def v01901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 69 ⟨5, 185, 3, 3, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01902. -/
noncomputable def v01902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 70 ⟨5, 185, 3, 3, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01903. -/
noncomputable def v01903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 71 ⟨5, 185, 3, 3, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01904. -/
noncomputable def v01904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 72 ⟨5, 185, 3, 3, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01905. -/
noncomputable def v01905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 73 ⟨5, 185, 3, 3, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01906. -/
noncomputable def v01906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 74 ⟨5, 185, 3, 3, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01907. -/
noncomputable def v01907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 75 ⟨5, 185, 3, 3, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01908. -/
noncomputable def v01908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 76 ⟨5, 185, 3, 3, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01909. -/
noncomputable def v01909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 77 ⟨5, 185, 3, 3, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01910. -/
noncomputable def v01910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 78 ⟨5, 185, 3, 3, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01911. -/
noncomputable def v01911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 79 ⟨5, 185, 3, 3, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01912. -/
noncomputable def v01912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 80 ⟨5, 185, 3, 3, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01913. -/
noncomputable def v01913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 81 ⟨5, 185, 3, 3, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01914. -/
noncomputable def v01914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 82 ⟨5, 185, 3, 3, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01915. -/
noncomputable def v01915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 83 ⟨5, 185, 3, 3, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01916. -/
noncomputable def v01916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 84 ⟨5, 185, 3, 3, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01917. -/
noncomputable def v01917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 85 ⟨5, 185, 3, 4, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01918. -/
noncomputable def v01918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 86 ⟨5, 185, 3, 4, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01919. -/
noncomputable def v01919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 87 ⟨5, 185, 3, 4, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01920. -/
noncomputable def v01920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 88 ⟨5, 185, 3, 4, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01921. -/
noncomputable def v01921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 89 ⟨5, 185, 3, 4, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01922. -/
noncomputable def v01922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 90 ⟨5, 185, 3, 4, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01923. -/
noncomputable def v01923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 91 ⟨5, 185, 3, 4, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01924. -/
noncomputable def v01924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 92 ⟨5, 185, 3, 4, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01925. -/
noncomputable def v01925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 93 ⟨5, 185, 3, 4, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01926. -/
noncomputable def v01926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 94 ⟨5, 185, 3, 4, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01927. -/
noncomputable def v01927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 95 ⟨5, 185, 3, 4, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01928. -/
noncomputable def v01928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 96 ⟨5, 185, 3, 4, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01929. -/
noncomputable def v01929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 97 ⟨5, 185, 3, 4, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01930. -/
noncomputable def v01930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 98 ⟨5, 185, 3, 4, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01931. -/
noncomputable def v01931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 99 ⟨5, 185, 3, 4, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01932. -/
noncomputable def v01932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 100 ⟨5, 185, 3, 4, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01933. -/
noncomputable def v01933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 101 ⟨5, 185, 3, 4, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01934. -/
noncomputable def v01934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 102 ⟨5, 185, 3, 4, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01935. -/
noncomputable def v01935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 103 ⟨5, 185, 3, 4, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01936. -/
noncomputable def v01936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 104 ⟨5, 185, 3, 4, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01937. -/
noncomputable def v01937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 105 ⟨5, 185, 3, 4, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01938. -/
noncomputable def v01938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 106 ⟨5, 185, 3, 7, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01939. -/
noncomputable def v01939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 107 ⟨5, 185, 3, 7, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01940. -/
noncomputable def v01940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 108 ⟨5, 185, 3, 7, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01941. -/
noncomputable def v01941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 109 ⟨5, 185, 3, 7, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01942. -/
noncomputable def v01942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 110 ⟨5, 185, 3, 7, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01943. -/
noncomputable def v01943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 111 ⟨5, 185, 3, 7, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01944. -/
noncomputable def v01944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 112 ⟨5, 185, 3, 7, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01945. -/
noncomputable def v01945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 113 ⟨5, 185, 3, 7, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01946. -/
noncomputable def v01946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 114 ⟨5, 185, 3, 7, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01947. -/
noncomputable def v01947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 115 ⟨5, 185, 3, 7, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01948. -/
noncomputable def v01948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 116 ⟨5, 185, 3, 7, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01949. -/
noncomputable def v01949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 117 ⟨5, 185, 3, 7, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01950. -/
noncomputable def v01950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 118 ⟨5, 185, 3, 7, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01951. -/
noncomputable def v01951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 119 ⟨5, 185, 3, 7, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01952. -/
noncomputable def v01952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 120 ⟨5, 185, 3, 7, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01953. -/
noncomputable def v01953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 121 ⟨5, 185, 3, 7, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01954. -/
noncomputable def v01954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 122 ⟨5, 185, 4, 4, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01955. -/
noncomputable def v01955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 123 ⟨5, 185, 4, 4, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01956. -/
noncomputable def v01956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 124 ⟨5, 185, 4, 4, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01957. -/
noncomputable def v01957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 125 ⟨5, 185, 4, 4, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01958. -/
noncomputable def v01958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 126 ⟨5, 185, 4, 4, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01959. -/
noncomputable def v01959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 127 ⟨5, 185, 4, 4, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01960. -/
noncomputable def v01960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 128 ⟨5, 185, 4, 4, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01961. -/
noncomputable def v01961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 129 ⟨5, 185, 4, 4, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01962. -/
noncomputable def v01962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 130 ⟨5, 185, 4, 4, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01963. -/
noncomputable def v01963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 131 ⟨5, 185, 4, 4, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01964. -/
noncomputable def v01964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 132 ⟨5, 185, 4, 4, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01965. -/
noncomputable def v01965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 133 ⟨5, 185, 4, 4, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01966. -/
noncomputable def v01966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 134 ⟨5, 185, 4, 4, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01967. -/
noncomputable def v01967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 135 ⟨5, 185, 4, 4, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01968. -/
noncomputable def v01968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 136 ⟨5, 185, 4, 4, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01969. -/
noncomputable def v01969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 137 ⟨5, 185, 4, 4, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01970. -/
noncomputable def v01970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 138 ⟨5, 185, 4, 4, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01971. -/
noncomputable def v01971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 139 ⟨5, 185, 4, 4, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01972. -/
noncomputable def v01972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 140 ⟨5, 185, 4, 4, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01973. -/
noncomputable def v01973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 141 ⟨5, 185, 4, 4, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01974. -/
noncomputable def v01974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 142 ⟨5, 185, 4, 4, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01975. -/
noncomputable def v01975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 143 ⟨5, 185, 4, 5, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01976. -/
noncomputable def v01976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 144 ⟨5, 185, 4, 5, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01977. -/
noncomputable def v01977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 145 ⟨5, 185, 4, 5, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01978. -/
noncomputable def v01978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 146 ⟨5, 185, 4, 5, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01979. -/
noncomputable def v01979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 147 ⟨5, 185, 4, 5, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01980. -/
noncomputable def v01980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 148 ⟨5, 185, 4, 5, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01981. -/
noncomputable def v01981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 149 ⟨5, 185, 4, 5, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01982. -/
noncomputable def v01982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 150 ⟨5, 185, 4, 5, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01983. -/
noncomputable def v01983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 151 ⟨5, 185, 4, 5, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01984. -/
noncomputable def v01984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 152 ⟨5, 185, 4, 5, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01985. -/
noncomputable def v01985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 153 ⟨5, 185, 4, 5, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01986. -/
noncomputable def v01986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 154 ⟨5, 185, 4, 5, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01987. -/
noncomputable def v01987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 155 ⟨5, 185, 4, 5, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01988. -/
noncomputable def v01988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 156 ⟨5, 185, 4, 5, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01989. -/
noncomputable def v01989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 157 ⟨5, 185, 4, 5, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01990. -/
noncomputable def v01990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 158 ⟨5, 185, 4, 5, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01991. -/
noncomputable def v01991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 159 ⟨5, 185, 4, 7, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01992. -/
noncomputable def v01992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 160 ⟨5, 185, 4, 7, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01993. -/
noncomputable def v01993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 161 ⟨5, 185, 4, 7, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01994. -/
noncomputable def v01994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 162 ⟨5, 185, 4, 7, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01995. -/
noncomputable def v01995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 163 ⟨5, 185, 4, 7, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01996. -/
noncomputable def v01996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 164 ⟨5, 185, 4, 7, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01997. -/
noncomputable def v01997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 165 ⟨5, 185, 4, 7, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01998. -/
noncomputable def v01998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 166 ⟨5, 185, 4, 7, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01999. -/
noncomputable def v01999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 167 ⟨5, 185, 4, 7, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02000. -/
noncomputable def v02000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 168 ⟨5, 185, 4, 7, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02001. -/
noncomputable def v02001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 169 ⟨5, 185, 4, 7, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02002. -/
noncomputable def v02002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 170 ⟨5, 185, 4, 7, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02003. -/
noncomputable def v02003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 171 ⟨5, 185, 4, 7, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02004. -/
noncomputable def v02004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 172 ⟨5, 185, 4, 7, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02005. -/
noncomputable def v02005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 173 ⟨5, 185, 4, 7, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02006. -/
noncomputable def v02006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 174 ⟨5, 185, 4, 7, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02007. -/
noncomputable def v02007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 175 ⟨5, 185, 4, 7, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02008. -/
noncomputable def v02008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 176 ⟨5, 185, 4, 7, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02009. -/
noncomputable def v02009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 177 ⟨5, 185, 4, 7, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02010. -/
noncomputable def v02010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 178 ⟨5, 185, 4, 7, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02011. -/
noncomputable def v02011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 179 ⟨5, 185, 4, 7, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02012. -/
noncomputable def v02012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 180 ⟨5, 185, 7, 7, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02013. -/
noncomputable def v02013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 181 ⟨5, 185, 7, 7, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02014. -/
noncomputable def v02014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 182 ⟨5, 185, 7, 7, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02015. -/
noncomputable def v02015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 183 ⟨5, 185, 7, 7, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02016. -/
noncomputable def v02016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 184 ⟨5, 185, 7, 7, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02017. -/
noncomputable def v02017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 185 ⟨5, 185, 7, 7, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02018. -/
noncomputable def v02018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 186 ⟨5, 185, 7, 7, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02019. -/
noncomputable def v02019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 187 ⟨5, 185, 7, 7, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02020. -/
noncomputable def v02020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 188 ⟨5, 185, 7, 7, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02021. -/
noncomputable def v02021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 189 ⟨5, 185, 7, 7, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02022. -/
noncomputable def v02022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 190 ⟨5, 185, 7, 7, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02023. -/
noncomputable def v02023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 191 ⟨5, 185, 7, 7, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02024. -/
noncomputable def v02024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 192 ⟨5, 185, 7, 7, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02025. -/
noncomputable def v02025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 193 ⟨5, 185, 7, 7, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02026. -/
noncomputable def v02026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 194 ⟨5, 185, 7, 7, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02027. -/
noncomputable def v02027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys185
    EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid 195 ⟨5, 185, 7, 7, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02028. -/
noncomputable def v02028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 0 ⟨5, 187, 0, 0, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02029. -/
noncomputable def v02029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 1 ⟨5, 187, 0, 0, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02030. -/
noncomputable def v02030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 2 ⟨5, 187, 0, 0, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02031. -/
noncomputable def v02031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 3 ⟨5, 187, 0, 0, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02032. -/
noncomputable def v02032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 4 ⟨5, 187, 0, 0, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02033. -/
noncomputable def v02033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 5 ⟨5, 187, 0, 0, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02034. -/
noncomputable def v02034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 6 ⟨5, 187, 0, 0, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02035. -/
noncomputable def v02035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 7 ⟨5, 187, 0, 0, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02036. -/
noncomputable def v02036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 8 ⟨5, 187, 0, 0, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02037. -/
noncomputable def v02037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 9 ⟨5, 187, 0, 0, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02038. -/
noncomputable def v02038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 10 ⟨5, 187, 0, 0, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02039. -/
noncomputable def v02039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 11 ⟨5, 187, 0, 0, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02040. -/
noncomputable def v02040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 12 ⟨5, 187, 0, 0, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02041. -/
noncomputable def v02041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 13 ⟨5, 187, 0, 0, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02042. -/
noncomputable def v02042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 14 ⟨5, 187, 0, 0, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02043. -/
noncomputable def v02043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 15 ⟨5, 187, 0, 0, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02044. -/
noncomputable def v02044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 16 ⟨5, 187, 0, 0, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02045. -/
noncomputable def v02045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 17 ⟨5, 187, 0, 0, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02046. -/
noncomputable def v02046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 18 ⟨5, 187, 0, 0, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02047. -/
noncomputable def v02047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 19 ⟨5, 187, 0, 0, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02048. -/
noncomputable def v02048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 20 ⟨5, 187, 0, 0, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02049. -/
noncomputable def v02049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 21 ⟨5, 187, 0, 1, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02050. -/
noncomputable def v02050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 22 ⟨5, 187, 0, 1, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02051. -/
noncomputable def v02051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 23 ⟨5, 187, 0, 1, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02052. -/
noncomputable def v02052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 24 ⟨5, 187, 0, 1, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02053. -/
noncomputable def v02053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 25 ⟨5, 187, 0, 1, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02054. -/
noncomputable def v02054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 26 ⟨5, 187, 0, 1, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02055. -/
noncomputable def v02055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 27 ⟨5, 187, 0, 1, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02056. -/
noncomputable def v02056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 28 ⟨5, 187, 0, 1, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02057. -/
noncomputable def v02057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 29 ⟨5, 187, 0, 1, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02058. -/
noncomputable def v02058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 30 ⟨5, 187, 0, 1, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02059. -/
noncomputable def v02059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 31 ⟨5, 187, 0, 1, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02060. -/
noncomputable def v02060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 32 ⟨5, 187, 0, 1, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02061. -/
noncomputable def v02061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 33 ⟨5, 187, 0, 1, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02062. -/
noncomputable def v02062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 34 ⟨5, 187, 0, 1, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02063. -/
noncomputable def v02063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 35 ⟨5, 187, 0, 1, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02064. -/
noncomputable def v02064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 36 ⟨5, 187, 0, 1, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02065. -/
noncomputable def v02065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 37 ⟨5, 187, 0, 3, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02066. -/
noncomputable def v02066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 38 ⟨5, 187, 0, 3, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02067. -/
noncomputable def v02067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 39 ⟨5, 187, 0, 3, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02068. -/
noncomputable def v02068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 40 ⟨5, 187, 0, 3, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02069. -/
noncomputable def v02069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 41 ⟨5, 187, 0, 3, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02070. -/
noncomputable def v02070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 42 ⟨5, 187, 0, 3, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02071. -/
noncomputable def v02071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 43 ⟨5, 187, 0, 3, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02072. -/
noncomputable def v02072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 44 ⟨5, 187, 0, 3, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02073. -/
noncomputable def v02073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 45 ⟨5, 187, 0, 3, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02074. -/
noncomputable def v02074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 46 ⟨5, 187, 0, 3, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02075. -/
noncomputable def v02075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 47 ⟨5, 187, 0, 3, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02076. -/
noncomputable def v02076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 48 ⟨5, 187, 0, 3, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02077. -/
noncomputable def v02077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 49 ⟨5, 187, 0, 3, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02078. -/
noncomputable def v02078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 50 ⟨5, 187, 0, 3, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02079. -/
noncomputable def v02079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 51 ⟨5, 187, 0, 3, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02080. -/
noncomputable def v02080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 52 ⟨5, 187, 0, 3, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02081. -/
noncomputable def v02081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 53 ⟨5, 187, 0, 3, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02082. -/
noncomputable def v02082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 54 ⟨5, 187, 0, 3, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02083. -/
noncomputable def v02083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 55 ⟨5, 187, 0, 3, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02084. -/
noncomputable def v02084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 56 ⟨5, 187, 0, 3, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02085. -/
noncomputable def v02085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 57 ⟨5, 187, 0, 3, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02086. -/
noncomputable def v02086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 58 ⟨5, 187, 0, 4, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02087. -/
noncomputable def v02087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 59 ⟨5, 187, 0, 4, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02088. -/
noncomputable def v02088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 60 ⟨5, 187, 0, 4, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02089. -/
noncomputable def v02089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 61 ⟨5, 187, 0, 4, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02090. -/
noncomputable def v02090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 62 ⟨5, 187, 0, 4, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02091. -/
noncomputable def v02091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 63 ⟨5, 187, 0, 4, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02092. -/
noncomputable def v02092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 64 ⟨5, 187, 0, 4, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02093. -/
noncomputable def v02093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 65 ⟨5, 187, 0, 4, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02094. -/
noncomputable def v02094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 66 ⟨5, 187, 0, 4, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02095. -/
noncomputable def v02095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 67 ⟨5, 187, 0, 4, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02096. -/
noncomputable def v02096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 68 ⟨5, 187, 0, 4, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02097. -/
noncomputable def v02097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 69 ⟨5, 187, 0, 4, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02098. -/
noncomputable def v02098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 70 ⟨5, 187, 0, 4, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02099. -/
noncomputable def v02099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 71 ⟨5, 187, 0, 4, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02100. -/
noncomputable def v02100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 72 ⟨5, 187, 0, 4, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02101. -/
noncomputable def v02101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 73 ⟨5, 187, 0, 4, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02102. -/
noncomputable def v02102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 74 ⟨5, 187, 0, 4, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02103. -/
noncomputable def v02103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 75 ⟨5, 187, 0, 4, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02104. -/
noncomputable def v02104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 76 ⟨5, 187, 0, 4, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02105. -/
noncomputable def v02105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 77 ⟨5, 187, 0, 4, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02106. -/
noncomputable def v02106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 78 ⟨5, 187, 0, 4, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02107. -/
noncomputable def v02107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 79 ⟨5, 187, 0, 5, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02108. -/
noncomputable def v02108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 80 ⟨5, 187, 0, 5, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02109. -/
noncomputable def v02109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 81 ⟨5, 187, 0, 5, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02110. -/
noncomputable def v02110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 82 ⟨5, 187, 0, 5, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02111. -/
noncomputable def v02111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 83 ⟨5, 187, 0, 5, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02112. -/
noncomputable def v02112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 84 ⟨5, 187, 0, 5, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02113. -/
noncomputable def v02113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 85 ⟨5, 187, 0, 5, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02114. -/
noncomputable def v02114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 86 ⟨5, 187, 0, 5, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02115. -/
noncomputable def v02115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 87 ⟨5, 187, 0, 5, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02116. -/
noncomputable def v02116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 88 ⟨5, 187, 0, 5, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02117. -/
noncomputable def v02117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 89 ⟨5, 187, 0, 5, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02118. -/
noncomputable def v02118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 90 ⟨5, 187, 0, 5, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02119. -/
noncomputable def v02119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 91 ⟨5, 187, 0, 5, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02120. -/
noncomputable def v02120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 92 ⟨5, 187, 0, 5, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02121. -/
noncomputable def v02121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 93 ⟨5, 187, 0, 5, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02122. -/
noncomputable def v02122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 94 ⟨5, 187, 0, 5, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02123. -/
noncomputable def v02123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 95 ⟨5, 187, 0, 5, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02124. -/
noncomputable def v02124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 96 ⟨5, 187, 0, 5, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02125. -/
noncomputable def v02125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 97 ⟨5, 187, 0, 5, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02126. -/
noncomputable def v02126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 98 ⟨5, 187, 0, 5, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02127. -/
noncomputable def v02127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 99 ⟨5, 187, 0, 5, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02128. -/
noncomputable def v02128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 100 ⟨5, 187, 0, 7, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02129. -/
noncomputable def v02129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 101 ⟨5, 187, 0, 7, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02130. -/
noncomputable def v02130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 102 ⟨5, 187, 0, 7, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02131. -/
noncomputable def v02131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 103 ⟨5, 187, 0, 7, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02132. -/
noncomputable def v02132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 104 ⟨5, 187, 0, 7, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02133. -/
noncomputable def v02133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 105 ⟨5, 187, 0, 7, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02134. -/
noncomputable def v02134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 106 ⟨5, 187, 0, 7, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02135. -/
noncomputable def v02135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 107 ⟨5, 187, 0, 7, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02136. -/
noncomputable def v02136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 108 ⟨5, 187, 0, 7, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02137. -/
noncomputable def v02137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 109 ⟨5, 187, 0, 7, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02138. -/
noncomputable def v02138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 110 ⟨5, 187, 0, 7, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02139. -/
noncomputable def v02139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 111 ⟨5, 187, 0, 7, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02140. -/
noncomputable def v02140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 112 ⟨5, 187, 0, 7, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02141. -/
noncomputable def v02141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 113 ⟨5, 187, 0, 7, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02142. -/
noncomputable def v02142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 114 ⟨5, 187, 0, 7, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02143. -/
noncomputable def v02143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 115 ⟨5, 187, 0, 7, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02144. -/
noncomputable def v02144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 116 ⟨5, 187, 0, 7, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02145. -/
noncomputable def v02145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 117 ⟨5, 187, 0, 7, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02146. -/
noncomputable def v02146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 118 ⟨5, 187, 0, 7, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02147. -/
noncomputable def v02147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 119 ⟨5, 187, 0, 7, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02148. -/
noncomputable def v02148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 120 ⟨5, 187, 0, 7, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02149. -/
noncomputable def v02149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 121 ⟨5, 187, 3, 3, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02150. -/
noncomputable def v02150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 122 ⟨5, 187, 3, 3, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02151. -/
noncomputable def v02151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 123 ⟨5, 187, 3, 3, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02152. -/
noncomputable def v02152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 124 ⟨5, 187, 3, 3, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02153. -/
noncomputable def v02153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 125 ⟨5, 187, 3, 3, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02154. -/
noncomputable def v02154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 126 ⟨5, 187, 3, 3, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02155. -/
noncomputable def v02155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 127 ⟨5, 187, 3, 3, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02156. -/
noncomputable def v02156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 128 ⟨5, 187, 3, 3, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02157. -/
noncomputable def v02157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 129 ⟨5, 187, 3, 3, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02158. -/
noncomputable def v02158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 130 ⟨5, 187, 3, 3, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02159. -/
noncomputable def v02159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 131 ⟨5, 187, 3, 3, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02160. -/
noncomputable def v02160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 132 ⟨5, 187, 3, 3, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02161. -/
noncomputable def v02161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 133 ⟨5, 187, 3, 3, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02162. -/
noncomputable def v02162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 134 ⟨5, 187, 3, 3, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02163. -/
noncomputable def v02163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 135 ⟨5, 187, 3, 3, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02164. -/
noncomputable def v02164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 136 ⟨5, 187, 3, 3, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02165. -/
noncomputable def v02165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 137 ⟨5, 187, 3, 4, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02166. -/
noncomputable def v02166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 138 ⟨5, 187, 3, 4, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02167. -/
noncomputable def v02167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 139 ⟨5, 187, 3, 4, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02168. -/
noncomputable def v02168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 140 ⟨5, 187, 3, 4, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02169. -/
noncomputable def v02169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 141 ⟨5, 187, 3, 4, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02170. -/
noncomputable def v02170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 142 ⟨5, 187, 3, 4, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02171. -/
noncomputable def v02171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 143 ⟨5, 187, 3, 4, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02172. -/
noncomputable def v02172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 144 ⟨5, 187, 3, 4, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02173. -/
noncomputable def v02173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 145 ⟨5, 187, 3, 4, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02174. -/
noncomputable def v02174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 146 ⟨5, 187, 3, 4, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02175. -/
noncomputable def v02175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 147 ⟨5, 187, 3, 4, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02176. -/
noncomputable def v02176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 148 ⟨5, 187, 3, 4, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02177. -/
noncomputable def v02177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 149 ⟨5, 187, 3, 4, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02178. -/
noncomputable def v02178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 150 ⟨5, 187, 3, 4, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02179. -/
noncomputable def v02179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 151 ⟨5, 187, 3, 4, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02180. -/
noncomputable def v02180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 152 ⟨5, 187, 3, 4, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02181. -/
noncomputable def v02181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 153 ⟨5, 187, 3, 5, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02182. -/
noncomputable def v02182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 154 ⟨5, 187, 3, 5, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02183. -/
noncomputable def v02183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 155 ⟨5, 187, 3, 5, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02184. -/
noncomputable def v02184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 156 ⟨5, 187, 3, 5, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02185. -/
noncomputable def v02185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 157 ⟨5, 187, 3, 5, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02186. -/
noncomputable def v02186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 158 ⟨5, 187, 3, 5, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02187. -/
noncomputable def v02187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 159 ⟨5, 187, 3, 5, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02188. -/
noncomputable def v02188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 160 ⟨5, 187, 3, 5, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02189. -/
noncomputable def v02189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 161 ⟨5, 187, 3, 5, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02190. -/
noncomputable def v02190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 162 ⟨5, 187, 3, 5, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02191. -/
noncomputable def v02191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 163 ⟨5, 187, 3, 5, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02192. -/
noncomputable def v02192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 164 ⟨5, 187, 3, 5, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02193. -/
noncomputable def v02193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 165 ⟨5, 187, 3, 5, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02194. -/
noncomputable def v02194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 166 ⟨5, 187, 3, 5, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02195. -/
noncomputable def v02195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 167 ⟨5, 187, 3, 5, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02196. -/
noncomputable def v02196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 168 ⟨5, 187, 3, 5, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02197. -/
noncomputable def v02197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 169 ⟨5, 187, 3, 5, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02198. -/
noncomputable def v02198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 170 ⟨5, 187, 3, 5, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02199. -/
noncomputable def v02199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 171 ⟨5, 187, 3, 5, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02200. -/
noncomputable def v02200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 172 ⟨5, 187, 3, 5, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02201. -/
noncomputable def v02201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 173 ⟨5, 187, 3, 5, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02202. -/
noncomputable def v02202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 174 ⟨5, 187, 4, 4, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02203. -/
noncomputable def v02203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 175 ⟨5, 187, 4, 4, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02204. -/
noncomputable def v02204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 176 ⟨5, 187, 4, 4, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02205. -/
noncomputable def v02205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 177 ⟨5, 187, 4, 4, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02206. -/
noncomputable def v02206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 178 ⟨5, 187, 4, 4, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02207. -/
noncomputable def v02207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 179 ⟨5, 187, 4, 4, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02208. -/
noncomputable def v02208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 180 ⟨5, 187, 4, 4, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02209. -/
noncomputable def v02209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 181 ⟨5, 187, 4, 4, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02210. -/
noncomputable def v02210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 182 ⟨5, 187, 4, 4, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02211. -/
noncomputable def v02211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 183 ⟨5, 187, 4, 4, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02212. -/
noncomputable def v02212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 184 ⟨5, 187, 4, 4, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02213. -/
noncomputable def v02213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 185 ⟨5, 187, 4, 4, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02214. -/
noncomputable def v02214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 186 ⟨5, 187, 4, 4, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02215. -/
noncomputable def v02215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 187 ⟨5, 187, 4, 4, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02216. -/
noncomputable def v02216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 188 ⟨5, 187, 4, 4, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02217. -/
noncomputable def v02217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 189 ⟨5, 187, 4, 4, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02218. -/
noncomputable def v02218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 190 ⟨5, 187, 4, 5, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02219. -/
noncomputable def v02219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 191 ⟨5, 187, 4, 5, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02220. -/
noncomputable def v02220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 192 ⟨5, 187, 4, 5, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02221. -/
noncomputable def v02221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 193 ⟨5, 187, 4, 5, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02222. -/
noncomputable def v02222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 194 ⟨5, 187, 4, 5, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02223. -/
noncomputable def v02223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 195 ⟨5, 187, 4, 5, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02224. -/
noncomputable def v02224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 196 ⟨5, 187, 4, 5, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02225. -/
noncomputable def v02225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 197 ⟨5, 187, 4, 5, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02226. -/
noncomputable def v02226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 198 ⟨5, 187, 4, 5, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02227. -/
noncomputable def v02227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 199 ⟨5, 187, 4, 5, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02228. -/
noncomputable def v02228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 200 ⟨5, 187, 4, 5, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02229. -/
noncomputable def v02229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 201 ⟨5, 187, 4, 5, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02230. -/
noncomputable def v02230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 202 ⟨5, 187, 4, 5, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02231. -/
noncomputable def v02231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 203 ⟨5, 187, 4, 5, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02232. -/
noncomputable def v02232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 204 ⟨5, 187, 4, 5, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02233. -/
noncomputable def v02233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 205 ⟨5, 187, 4, 5, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02234. -/
noncomputable def v02234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 206 ⟨5, 187, 4, 5, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02235. -/
noncomputable def v02235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 207 ⟨5, 187, 4, 5, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02236. -/
noncomputable def v02236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 208 ⟨5, 187, 4, 5, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02237. -/
noncomputable def v02237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 209 ⟨5, 187, 4, 5, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02238. -/
noncomputable def v02238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 210 ⟨5, 187, 4, 5, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02239. -/
noncomputable def v02239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 211 ⟨5, 187, 5, 5, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02240. -/
noncomputable def v02240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 212 ⟨5, 187, 5, 5, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02241. -/
noncomputable def v02241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 213 ⟨5, 187, 5, 5, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02242. -/
noncomputable def v02242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 214 ⟨5, 187, 5, 5, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02243. -/
noncomputable def v02243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 215 ⟨5, 187, 5, 5, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02244. -/
noncomputable def v02244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 216 ⟨5, 187, 5, 5, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02245. -/
noncomputable def v02245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 217 ⟨5, 187, 5, 5, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02246. -/
noncomputable def v02246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 218 ⟨5, 187, 5, 5, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02247. -/
noncomputable def v02247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 219 ⟨5, 187, 5, 5, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02248. -/
noncomputable def v02248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 220 ⟨5, 187, 5, 5, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02249. -/
noncomputable def v02249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 221 ⟨5, 187, 5, 5, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02250. -/
noncomputable def v02250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 222 ⟨5, 187, 5, 5, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02251. -/
noncomputable def v02251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 223 ⟨5, 187, 5, 5, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02252. -/
noncomputable def v02252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 224 ⟨5, 187, 5, 5, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02253. -/
noncomputable def v02253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 225 ⟨5, 187, 5, 5, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02254. -/
noncomputable def v02254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 226 ⟨5, 187, 5, 5, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02255. -/
noncomputable def v02255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 227 ⟨5, 187, 5, 5, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02256. -/
noncomputable def v02256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 228 ⟨5, 187, 5, 5, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02257. -/
noncomputable def v02257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 229 ⟨5, 187, 5, 5, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02258. -/
noncomputable def v02258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 230 ⟨5, 187, 5, 5, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02259. -/
noncomputable def v02259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 231 ⟨5, 187, 5, 5, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02260. -/
noncomputable def v02260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 232 ⟨5, 187, 5, 7, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02261. -/
noncomputable def v02261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 233 ⟨5, 187, 5, 7, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02262. -/
noncomputable def v02262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 234 ⟨5, 187, 5, 7, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02263. -/
noncomputable def v02263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 235 ⟨5, 187, 5, 7, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02264. -/
noncomputable def v02264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 236 ⟨5, 187, 5, 7, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02265. -/
noncomputable def v02265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 237 ⟨5, 187, 5, 7, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02266. -/
noncomputable def v02266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 238 ⟨5, 187, 5, 7, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02267. -/
noncomputable def v02267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 239 ⟨5, 187, 5, 7, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02268. -/
noncomputable def v02268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 240 ⟨5, 187, 5, 7, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02269. -/
noncomputable def v02269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 241 ⟨5, 187, 5, 7, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02270. -/
noncomputable def v02270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 242 ⟨5, 187, 5, 7, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02271. -/
noncomputable def v02271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 243 ⟨5, 187, 5, 7, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02272. -/
noncomputable def v02272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 244 ⟨5, 187, 5, 7, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02273. -/
noncomputable def v02273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 245 ⟨5, 187, 5, 7, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02274. -/
noncomputable def v02274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 246 ⟨5, 187, 5, 7, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02275. -/
noncomputable def v02275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys187
    EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid 247 ⟨5, 187, 5, 7, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02276. -/
noncomputable def v02276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 0 ⟨5, 191, 0, 0, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02277. -/
noncomputable def v02277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 1 ⟨5, 191, 0, 0, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02278. -/
noncomputable def v02278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 2 ⟨5, 191, 0, 0, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02279. -/
noncomputable def v02279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 3 ⟨5, 191, 0, 0, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02280. -/
noncomputable def v02280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 4 ⟨5, 191, 0, 0, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02281. -/
noncomputable def v02281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 5 ⟨5, 191, 0, 0, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02282. -/
noncomputable def v02282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 6 ⟨5, 191, 0, 0, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02283. -/
noncomputable def v02283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 7 ⟨5, 191, 0, 0, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02284. -/
noncomputable def v02284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 8 ⟨5, 191, 0, 0, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02285. -/
noncomputable def v02285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 9 ⟨5, 191, 0, 0, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02286. -/
noncomputable def v02286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 10 ⟨5, 191, 0, 0, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02287. -/
noncomputable def v02287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 11 ⟨5, 191, 0, 0, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02288. -/
noncomputable def v02288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 12 ⟨5, 191, 0, 0, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02289. -/
noncomputable def v02289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 13 ⟨5, 191, 0, 0, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02290. -/
noncomputable def v02290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 14 ⟨5, 191, 0, 0, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02291. -/
noncomputable def v02291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 15 ⟨5, 191, 0, 0, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02292. -/
noncomputable def v02292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 16 ⟨5, 191, 0, 1, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02293. -/
noncomputable def v02293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 17 ⟨5, 191, 0, 1, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02294. -/
noncomputable def v02294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 18 ⟨5, 191, 0, 1, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02295. -/
noncomputable def v02295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 19 ⟨5, 191, 0, 1, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02296. -/
noncomputable def v02296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 20 ⟨5, 191, 0, 1, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02297. -/
noncomputable def v02297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 21 ⟨5, 191, 0, 1, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02298. -/
noncomputable def v02298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 22 ⟨5, 191, 0, 1, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02299. -/
noncomputable def v02299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 23 ⟨5, 191, 0, 1, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02300. -/
noncomputable def v02300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 24 ⟨5, 191, 0, 1, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02301. -/
noncomputable def v02301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 25 ⟨5, 191, 0, 1, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02302. -/
noncomputable def v02302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 26 ⟨5, 191, 0, 1, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02303. -/
noncomputable def v02303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 27 ⟨5, 191, 0, 1, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02304. -/
noncomputable def v02304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 28 ⟨5, 191, 0, 1, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02305. -/
noncomputable def v02305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 29 ⟨5, 191, 0, 1, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02306. -/
noncomputable def v02306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 30 ⟨5, 191, 0, 1, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02307. -/
noncomputable def v02307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 31 ⟨5, 191, 0, 1, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02308. -/
noncomputable def v02308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 32 ⟨5, 191, 0, 3, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02309. -/
noncomputable def v02309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 33 ⟨5, 191, 0, 3, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02310. -/
noncomputable def v02310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 34 ⟨5, 191, 0, 3, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02311. -/
noncomputable def v02311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 35 ⟨5, 191, 0, 3, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02312. -/
noncomputable def v02312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 36 ⟨5, 191, 0, 3, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02313. -/
noncomputable def v02313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 37 ⟨5, 191, 0, 3, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02314. -/
noncomputable def v02314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 38 ⟨5, 191, 0, 3, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02315. -/
noncomputable def v02315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 39 ⟨5, 191, 0, 3, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02316. -/
noncomputable def v02316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 40 ⟨5, 191, 0, 3, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02317. -/
noncomputable def v02317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 41 ⟨5, 191, 0, 3, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02318. -/
noncomputable def v02318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 42 ⟨5, 191, 0, 3, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02319. -/
noncomputable def v02319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 43 ⟨5, 191, 0, 3, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02320. -/
noncomputable def v02320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 44 ⟨5, 191, 0, 3, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02321. -/
noncomputable def v02321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 45 ⟨5, 191, 0, 3, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02322. -/
noncomputable def v02322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 46 ⟨5, 191, 0, 3, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02323. -/
noncomputable def v02323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 47 ⟨5, 191, 0, 3, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02324. -/
noncomputable def v02324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 48 ⟨5, 191, 0, 4, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02325. -/
noncomputable def v02325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 49 ⟨5, 191, 0, 4, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02326. -/
noncomputable def v02326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 50 ⟨5, 191, 0, 4, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02327. -/
noncomputable def v02327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 51 ⟨5, 191, 0, 4, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02328. -/
noncomputable def v02328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 52 ⟨5, 191, 0, 4, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02329. -/
noncomputable def v02329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 53 ⟨5, 191, 0, 4, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02330. -/
noncomputable def v02330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 54 ⟨5, 191, 0, 4, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02331. -/
noncomputable def v02331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 55 ⟨5, 191, 0, 4, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02332. -/
noncomputable def v02332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 56 ⟨5, 191, 0, 4, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02333. -/
noncomputable def v02333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 57 ⟨5, 191, 0, 4, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02334. -/
noncomputable def v02334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 58 ⟨5, 191, 0, 4, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02335. -/
noncomputable def v02335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 59 ⟨5, 191, 0, 4, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02336. -/
noncomputable def v02336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 60 ⟨5, 191, 0, 4, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02337. -/
noncomputable def v02337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 61 ⟨5, 191, 0, 4, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02338. -/
noncomputable def v02338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 62 ⟨5, 191, 0, 4, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02339. -/
noncomputable def v02339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 63 ⟨5, 191, 0, 4, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02340. -/
noncomputable def v02340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 64 ⟨5, 191, 0, 4, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02341. -/
noncomputable def v02341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 65 ⟨5, 191, 0, 4, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02342. -/
noncomputable def v02342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 66 ⟨5, 191, 0, 4, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02343. -/
noncomputable def v02343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 67 ⟨5, 191, 0, 4, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02344. -/
noncomputable def v02344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 68 ⟨5, 191, 0, 4, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02345. -/
noncomputable def v02345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 69 ⟨5, 191, 0, 7, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02346. -/
noncomputable def v02346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 70 ⟨5, 191, 0, 7, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02347. -/
noncomputable def v02347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 71 ⟨5, 191, 0, 7, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02348. -/
noncomputable def v02348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 72 ⟨5, 191, 0, 7, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02349. -/
noncomputable def v02349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 73 ⟨5, 191, 0, 7, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02350. -/
noncomputable def v02350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 74 ⟨5, 191, 0, 7, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02351. -/
noncomputable def v02351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 75 ⟨5, 191, 0, 7, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02352. -/
noncomputable def v02352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 76 ⟨5, 191, 0, 7, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02353. -/
noncomputable def v02353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 77 ⟨5, 191, 0, 7, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02354. -/
noncomputable def v02354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 78 ⟨5, 191, 0, 7, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02355. -/
noncomputable def v02355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 79 ⟨5, 191, 0, 7, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02356. -/
noncomputable def v02356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 80 ⟨5, 191, 0, 7, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02357. -/
noncomputable def v02357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 81 ⟨5, 191, 0, 7, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02358. -/
noncomputable def v02358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 82 ⟨5, 191, 0, 7, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02359. -/
noncomputable def v02359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 83 ⟨5, 191, 0, 7, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02360. -/
noncomputable def v02360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 84 ⟨5, 191, 0, 7, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02361. -/
noncomputable def v02361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 85 ⟨5, 191, 3, 3, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02362. -/
noncomputable def v02362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 86 ⟨5, 191, 3, 3, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02363. -/
noncomputable def v02363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 87 ⟨5, 191, 3, 3, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02364. -/
noncomputable def v02364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 88 ⟨5, 191, 3, 3, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02365. -/
noncomputable def v02365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 89 ⟨5, 191, 3, 3, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02366. -/
noncomputable def v02366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 90 ⟨5, 191, 3, 3, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02367. -/
noncomputable def v02367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 91 ⟨5, 191, 3, 3, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02368. -/
noncomputable def v02368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 92 ⟨5, 191, 3, 3, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02369. -/
noncomputable def v02369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 93 ⟨5, 191, 3, 3, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02370. -/
noncomputable def v02370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 94 ⟨5, 191, 3, 3, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02371. -/
noncomputable def v02371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 95 ⟨5, 191, 3, 3, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02372. -/
noncomputable def v02372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 96 ⟨5, 191, 3, 4, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02373. -/
noncomputable def v02373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 97 ⟨5, 191, 3, 4, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02374. -/
noncomputable def v02374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 98 ⟨5, 191, 3, 4, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02375. -/
noncomputable def v02375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 99 ⟨5, 191, 3, 4, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02376. -/
noncomputable def v02376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 100 ⟨5, 191, 3, 4, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02377. -/
noncomputable def v02377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 101 ⟨5, 191, 3, 4, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02378. -/
noncomputable def v02378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 102 ⟨5, 191, 3, 4, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02379. -/
noncomputable def v02379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 103 ⟨5, 191, 3, 4, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02380. -/
noncomputable def v02380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 104 ⟨5, 191, 3, 4, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02381. -/
noncomputable def v02381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 105 ⟨5, 191, 3, 4, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02382. -/
noncomputable def v02382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 106 ⟨5, 191, 3, 4, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02383. -/
noncomputable def v02383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 107 ⟨5, 191, 3, 4, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02384. -/
noncomputable def v02384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 108 ⟨5, 191, 3, 4, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02385. -/
noncomputable def v02385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 109 ⟨5, 191, 3, 4, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02386. -/
noncomputable def v02386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 110 ⟨5, 191, 3, 4, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02387. -/
noncomputable def v02387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 111 ⟨5, 191, 3, 4, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02388. -/
noncomputable def v02388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 112 ⟨5, 191, 4, 4, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02389. -/
noncomputable def v02389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 113 ⟨5, 191, 4, 4, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02390. -/
noncomputable def v02390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 114 ⟨5, 191, 4, 4, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02391. -/
noncomputable def v02391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 115 ⟨5, 191, 4, 4, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02392. -/
noncomputable def v02392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 116 ⟨5, 191, 4, 4, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02393. -/
noncomputable def v02393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 117 ⟨5, 191, 4, 4, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02394. -/
noncomputable def v02394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 118 ⟨5, 191, 4, 4, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02395. -/
noncomputable def v02395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 119 ⟨5, 191, 4, 4, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02396. -/
noncomputable def v02396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 120 ⟨5, 191, 4, 4, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02397. -/
noncomputable def v02397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 121 ⟨5, 191, 4, 4, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02398. -/
noncomputable def v02398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 122 ⟨5, 191, 4, 4, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02399. -/
noncomputable def v02399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 123 ⟨5, 191, 4, 4, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02400. -/
noncomputable def v02400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 124 ⟨5, 191, 4, 4, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02401. -/
noncomputable def v02401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 125 ⟨5, 191, 4, 4, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02402. -/
noncomputable def v02402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 126 ⟨5, 191, 4, 4, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02403. -/
noncomputable def v02403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 127 ⟨5, 191, 4, 4, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02404. -/
noncomputable def v02404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 128 ⟨5, 191, 4, 5, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02405. -/
noncomputable def v02405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 129 ⟨5, 191, 4, 5, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02406. -/
noncomputable def v02406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 130 ⟨5, 191, 4, 5, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02407. -/
noncomputable def v02407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 131 ⟨5, 191, 4, 5, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02408. -/
noncomputable def v02408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 132 ⟨5, 191, 4, 5, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02409. -/
noncomputable def v02409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 133 ⟨5, 191, 4, 5, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02410. -/
noncomputable def v02410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 134 ⟨5, 191, 4, 5, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02411. -/
noncomputable def v02411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 135 ⟨5, 191, 4, 5, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02412. -/
noncomputable def v02412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 136 ⟨5, 191, 4, 5, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02413. -/
noncomputable def v02413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 137 ⟨5, 191, 4, 5, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02414. -/
noncomputable def v02414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 138 ⟨5, 191, 4, 5, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02415. -/
noncomputable def v02415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 139 ⟨5, 191, 4, 5, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02416. -/
noncomputable def v02416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 140 ⟨5, 191, 4, 5, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02417. -/
noncomputable def v02417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 141 ⟨5, 191, 4, 5, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02418. -/
noncomputable def v02418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 142 ⟨5, 191, 4, 5, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02419. -/
noncomputable def v02419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys191
    EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid 143 ⟨5, 191, 4, 5, #[2, 0, 0, 0, 0]⟩
    rfl
end EN.Certificate.SharedKeys
