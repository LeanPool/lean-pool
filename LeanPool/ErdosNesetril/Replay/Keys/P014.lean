/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The verified pattern and serialization equality for canonical key entry 06811. -/
noncomputable def v06811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 0 ⟨6, 767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06812. -/
noncomputable def v06812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 1 ⟨6, 767, 0, 0, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06813. -/
noncomputable def v06813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 2 ⟨6, 767, 0, 0, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06814. -/
noncomputable def v06814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 3 ⟨6, 767, 0, 0, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06815. -/
noncomputable def v06815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 4 ⟨6, 767, 0, 0, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06816. -/
noncomputable def v06816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 5 ⟨6, 767, 0, 0, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06817. -/
noncomputable def v06817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 6 ⟨6, 767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06818. -/
noncomputable def v06818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 7 ⟨6, 767, 0, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06819. -/
noncomputable def v06819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 8 ⟨6, 767, 0, 1, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06820. -/
noncomputable def v06820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 9 ⟨6, 767, 0, 1, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06821. -/
noncomputable def v06821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 10 ⟨6, 767, 0, 1, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06822. -/
noncomputable def v06822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 11 ⟨6, 767, 0, 1, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06823. -/
noncomputable def v06823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 12 ⟨6, 767, 0, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06824. -/
noncomputable def v06824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 13 ⟨6, 767, 0, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06825. -/
noncomputable def v06825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 14 ⟨6, 767, 0, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06826. -/
noncomputable def v06826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 15 ⟨6, 767, 0, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06827. -/
noncomputable def v06827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 16 ⟨6, 767, 0, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06828. -/
noncomputable def v06828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 17 ⟨6, 767, 0, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06829. -/
noncomputable def v06829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 18 ⟨6, 767, 0, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06830. -/
noncomputable def v06830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 19 ⟨6, 767, 0, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06831. -/
noncomputable def v06831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 20 ⟨6, 767, 0, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06832. -/
noncomputable def v06832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 21 ⟨6, 767, 0, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06833. -/
noncomputable def v06833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 22 ⟨6, 767, 0, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06834. -/
noncomputable def v06834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 23 ⟨6, 767, 0, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06835. -/
noncomputable def v06835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 24 ⟨6, 767, 0, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06836. -/
noncomputable def v06836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 25 ⟨6, 767, 0, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06837. -/
noncomputable def v06837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 26 ⟨6, 767, 0, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06838. -/
noncomputable def v06838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 27 ⟨6, 767, 0, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06839. -/
noncomputable def v06839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 28 ⟨6, 767, 0, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06840. -/
noncomputable def v06840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 29 ⟨6, 767, 0, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06841. -/
noncomputable def v06841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 30 ⟨6, 767, 0, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06842. -/
noncomputable def v06842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 31 ⟨6, 767, 0, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06843. -/
noncomputable def v06843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 32 ⟨6, 767, 0, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06844. -/
noncomputable def v06844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 33 ⟨6, 767, 0, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06845. -/
noncomputable def v06845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 34 ⟨6, 767, 0, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06846. -/
noncomputable def v06846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 35 ⟨6, 767, 0, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06847. -/
noncomputable def v06847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 36 ⟨6, 767, 0, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06848. -/
noncomputable def v06848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 37 ⟨6, 767, 0, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06849. -/
noncomputable def v06849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 38 ⟨6, 767, 0, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06850. -/
noncomputable def v06850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 39 ⟨6, 767, 0, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06851. -/
noncomputable def v06851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 40 ⟨6, 767, 0, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06852. -/
noncomputable def v06852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 41 ⟨6, 767, 0, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06853. -/
noncomputable def v06853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 42 ⟨6, 767, 0, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06854. -/
noncomputable def v06854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 43 ⟨6, 767, 0, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06855. -/
noncomputable def v06855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 44 ⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06856. -/
noncomputable def v06856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 45 ⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06857. -/
noncomputable def v06857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 46 ⟨6, 767, 1, 1, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06858. -/
noncomputable def v06858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 47 ⟨6, 767, 1, 1, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06859. -/
noncomputable def v06859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 48 ⟨6, 767, 1, 1, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06860. -/
noncomputable def v06860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 49 ⟨6, 767, 1, 1, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06861. -/
noncomputable def v06861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 50 ⟨6, 767, 1, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06862. -/
noncomputable def v06862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 51 ⟨6, 767, 1, 2, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06863. -/
noncomputable def v06863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 52 ⟨6, 767, 1, 2, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06864. -/
noncomputable def v06864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 53 ⟨6, 767, 1, 2, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06865. -/
noncomputable def v06865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 54 ⟨6, 767, 1, 2, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06866. -/
noncomputable def v06866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 55 ⟨6, 767, 1, 2, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06867. -/
noncomputable def v06867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 56 ⟨6, 767, 1, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06868. -/
noncomputable def v06868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 57 ⟨6, 767, 1, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06869. -/
noncomputable def v06869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 58 ⟨6, 767, 1, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06870. -/
noncomputable def v06870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 59 ⟨6, 767, 1, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06871. -/
noncomputable def v06871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 60 ⟨6, 767, 1, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06872. -/
noncomputable def v06872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 61 ⟨6, 767, 1, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06873. -/
noncomputable def v06873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 62 ⟨6, 767, 1, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06874. -/
noncomputable def v06874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 63 ⟨6, 767, 1, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06875. -/
noncomputable def v06875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 64 ⟨6, 767, 1, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06876. -/
noncomputable def v06876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 65 ⟨6, 767, 1, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06877. -/
noncomputable def v06877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 66 ⟨6, 767, 1, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06878. -/
noncomputable def v06878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 67 ⟨6, 767, 1, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06879. -/
noncomputable def v06879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 68 ⟨6, 767, 1, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06880. -/
noncomputable def v06880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 69 ⟨6, 767, 1, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06881. -/
noncomputable def v06881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 70 ⟨6, 767, 1, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06882. -/
noncomputable def v06882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 71 ⟨6, 767, 1, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06883. -/
noncomputable def v06883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 72 ⟨6, 767, 1, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06884. -/
noncomputable def v06884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 73 ⟨6, 767, 1, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06885. -/
noncomputable def v06885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 74 ⟨6, 767, 1, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06886. -/
noncomputable def v06886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 75 ⟨6, 767, 1, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06887. -/
noncomputable def v06887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 76 ⟨6, 767, 1, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06888. -/
noncomputable def v06888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 77 ⟨6, 767, 1, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06889. -/
noncomputable def v06889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 78 ⟨6, 767, 1, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06890. -/
noncomputable def v06890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 79 ⟨6, 767, 1, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06891. -/
noncomputable def v06891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 80 ⟨6, 767, 1, 6, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06892. -/
noncomputable def v06892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 81 ⟨6, 767, 1, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06893. -/
noncomputable def v06893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 82 ⟨6, 767, 1, 6, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06894. -/
noncomputable def v06894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 83 ⟨6, 767, 1, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06895. -/
noncomputable def v06895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 84 ⟨6, 767, 1, 6, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06896. -/
noncomputable def v06896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 85 ⟨6, 767, 1, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06897. -/
noncomputable def v06897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 86 ⟨6, 767, 1, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06898. -/
noncomputable def v06898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 87 ⟨6, 767, 1, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06899. -/
noncomputable def v06899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 88 ⟨6, 767, 1, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06900. -/
noncomputable def v06900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 89 ⟨6, 767, 1, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06901. -/
noncomputable def v06901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 90 ⟨6, 767, 1, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06902. -/
noncomputable def v06902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 91 ⟨6, 767, 1, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06903. -/
noncomputable def v06903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 92 ⟨6, 767, 1, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06904. -/
noncomputable def v06904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 93 ⟨6, 767, 1, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06905. -/
noncomputable def v06905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 94 ⟨6, 767, 1, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06906. -/
noncomputable def v06906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 95 ⟨6, 767, 1, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06907. -/
noncomputable def v06907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 96 ⟨6, 767, 1, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06908. -/
noncomputable def v06908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 97 ⟨6, 767, 1, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06909. -/
noncomputable def v06909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 98 ⟨6, 767, 1, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06910. -/
noncomputable def v06910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 99 ⟨6, 767, 3, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06911. -/
noncomputable def v06911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 100 ⟨6, 767, 3, 3, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06912. -/
noncomputable def v06912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 101 ⟨6, 767, 3, 3, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06913. -/
noncomputable def v06913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 102 ⟨6, 767, 3, 3, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06914. -/
noncomputable def v06914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 103 ⟨6, 767, 3, 3, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06915. -/
noncomputable def v06915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 104 ⟨6, 767, 3, 3, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06916. -/
noncomputable def v06916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 105 ⟨6, 767, 3, 4, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06917. -/
noncomputable def v06917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 106 ⟨6, 767, 3, 4, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06918. -/
noncomputable def v06918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 107 ⟨6, 767, 3, 4, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06919. -/
noncomputable def v06919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 108 ⟨6, 767, 3, 4, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06920. -/
noncomputable def v06920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 109 ⟨6, 767, 3, 4, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06921. -/
noncomputable def v06921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 110 ⟨6, 767, 3, 4, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06922. -/
noncomputable def v06922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 111 ⟨6, 767, 3, 5, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06923. -/
noncomputable def v06923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 112 ⟨6, 767, 3, 5, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06924. -/
noncomputable def v06924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 113 ⟨6, 767, 3, 5, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06925. -/
noncomputable def v06925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 114 ⟨6, 767, 3, 5, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06926. -/
noncomputable def v06926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 115 ⟨6, 767, 3, 5, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06927. -/
noncomputable def v06927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 116 ⟨6, 767, 3, 5, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06928. -/
noncomputable def v06928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 117 ⟨6, 767, 3, 5, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06929. -/
noncomputable def v06929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 118 ⟨6, 767, 3, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06930. -/
noncomputable def v06930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 119 ⟨6, 767, 3, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06931. -/
noncomputable def v06931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 120 ⟨6, 767, 3, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06932. -/
noncomputable def v06932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 121 ⟨6, 767, 3, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06933. -/
noncomputable def v06933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 122 ⟨6, 767, 3, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06934. -/
noncomputable def v06934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 123 ⟨6, 767, 3, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06935. -/
noncomputable def v06935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 124 ⟨6, 767, 3, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06936. -/
noncomputable def v06936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 125 ⟨6, 767, 3, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06937. -/
noncomputable def v06937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 126 ⟨6, 767, 3, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06938. -/
noncomputable def v06938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 127 ⟨6, 767, 3, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06939. -/
noncomputable def v06939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 128 ⟨6, 767, 3, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06940. -/
noncomputable def v06940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 129 ⟨6, 767, 3, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06941. -/
noncomputable def v06941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 130 ⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06942. -/
noncomputable def v06942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 131 ⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06943. -/
noncomputable def v06943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 132 ⟨6, 767, 4, 4, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06944. -/
noncomputable def v06944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 133 ⟨6, 767, 4, 4, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06945. -/
noncomputable def v06945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 134 ⟨6, 767, 4, 4, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06946. -/
noncomputable def v06946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 135 ⟨6, 767, 4, 4, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06947. -/
noncomputable def v06947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 136 ⟨6, 767, 4, 5, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06948. -/
noncomputable def v06948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 137 ⟨6, 767, 4, 5, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06949. -/
noncomputable def v06949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 138 ⟨6, 767, 4, 5, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06950. -/
noncomputable def v06950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 139 ⟨6, 767, 4, 5, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06951. -/
noncomputable def v06951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 140 ⟨6, 767, 4, 5, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06952. -/
noncomputable def v06952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 141 ⟨6, 767, 4, 5, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06953. -/
noncomputable def v06953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 142 ⟨6, 767, 4, 5, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06954. -/
noncomputable def v06954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 143 ⟨6, 767, 4, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06955. -/
noncomputable def v06955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 144 ⟨6, 767, 4, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06956. -/
noncomputable def v06956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 145 ⟨6, 767, 4, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06957. -/
noncomputable def v06957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 146 ⟨6, 767, 4, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06958. -/
noncomputable def v06958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 147 ⟨6, 767, 4, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06959. -/
noncomputable def v06959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 148 ⟨6, 767, 4, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06960. -/
noncomputable def v06960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 149 ⟨6, 767, 4, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06961. -/
noncomputable def v06961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 150 ⟨6, 767, 4, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06962. -/
noncomputable def v06962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 151 ⟨6, 767, 4, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06963. -/
noncomputable def v06963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 152 ⟨6, 767, 4, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06964. -/
noncomputable def v06964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 153 ⟨6, 767, 4, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06965. -/
noncomputable def v06965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 154 ⟨6, 767, 4, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06966. -/
noncomputable def v06966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 155 ⟨6, 767, 5, 5, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06967. -/
noncomputable def v06967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 156 ⟨6, 767, 5, 5, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06968. -/
noncomputable def v06968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 157 ⟨6, 767, 5, 5, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06969. -/
noncomputable def v06969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 158 ⟨6, 767, 5, 5, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06970. -/
noncomputable def v06970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 159 ⟨6, 767, 5, 5, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06971. -/
noncomputable def v06971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 160 ⟨6, 767, 5, 5, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06972. -/
noncomputable def v06972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 161 ⟨6, 767, 5, 5, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06973. -/
noncomputable def v06973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 162 ⟨6, 767, 5, 6, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06974. -/
noncomputable def v06974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 163 ⟨6, 767, 5, 6, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06975. -/
noncomputable def v06975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 164 ⟨6, 767, 5, 6, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06976. -/
noncomputable def v06976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 165 ⟨6, 767, 5, 6, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06977. -/
noncomputable def v06977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 166 ⟨6, 767, 5, 6, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06978. -/
noncomputable def v06978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 167 ⟨6, 767, 5, 6, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06979. -/
noncomputable def v06979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 168 ⟨6, 767, 5, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06980. -/
noncomputable def v06980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 169 ⟨6, 767, 5, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06981. -/
noncomputable def v06981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 170 ⟨6, 767, 5, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06982. -/
noncomputable def v06982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 171 ⟨6, 767, 5, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06983. -/
noncomputable def v06983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 172 ⟨6, 767, 5, 7, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06984. -/
noncomputable def v06984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 173 ⟨6, 767, 5, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06985. -/
noncomputable def v06985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 174 ⟨6, 767, 5, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06986. -/
noncomputable def v06986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 175 ⟨6, 767, 5, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06987. -/
noncomputable def v06987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 176 ⟨6, 767, 5, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06988. -/
noncomputable def v06988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 177 ⟨6, 767, 5, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06989. -/
noncomputable def v06989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 178 ⟨6, 767, 5, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06990. -/
noncomputable def v06990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 179 ⟨6, 767, 5, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06991. -/
noncomputable def v06991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 180 ⟨6, 767, 5, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06992. -/
noncomputable def v06992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 181 ⟨6, 767, 5, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06993. -/
noncomputable def v06993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 182 ⟨6, 767, 7, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06994. -/
noncomputable def v06994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 183 ⟨6, 767, 7, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06995. -/
noncomputable def v06995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 184 ⟨6, 767, 7, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06996. -/
noncomputable def v06996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 185 ⟨6, 767, 7, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06997. -/
noncomputable def v06997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 186 ⟨6, 767, 7, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06998. -/
noncomputable def v06998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 187 ⟨6, 767, 7, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06999. -/
noncomputable def v06999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 188 ⟨6, 767, 7, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07000. -/
noncomputable def v07000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 189 ⟨6, 767, 7, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07001. -/
noncomputable def v07001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 190 ⟨6, 767, 7, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07002. -/
noncomputable def v07002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 191 ⟨6, 767, 7, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07003. -/
noncomputable def v07003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 192 ⟨6, 767, 7, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07004. -/
noncomputable def v07004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 193 ⟨6, 767, 7, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07005. -/
noncomputable def v07005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 194 ⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07006. -/
noncomputable def v07006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 195 ⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07007. -/
noncomputable def v07007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 196 ⟨6, 767, 9, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07008. -/
noncomputable def v07008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 197 ⟨6, 767, 9, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07009. -/
noncomputable def v07009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 198 ⟨6, 767, 9, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07010. -/
noncomputable def v07010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys767
    EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid 199 ⟨6, 767, 9, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07011. -/
noncomputable def v07011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 0 ⟨6, 922, 1, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07012. -/
noncomputable def v07012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 1 ⟨6, 922, 1, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07013. -/
noncomputable def v07013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 2 ⟨6, 922, 1, 1, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07014. -/
noncomputable def v07014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 3 ⟨6, 922, 1, 1, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07015. -/
noncomputable def v07015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 4 ⟨6, 922, 1, 1, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07016. -/
noncomputable def v07016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 5 ⟨6, 922, 1, 1, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07017. -/
noncomputable def v07017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 6 ⟨6, 922, 1, 3, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07018. -/
noncomputable def v07018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 7 ⟨6, 922, 1, 3, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07019. -/
noncomputable def v07019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 8 ⟨6, 922, 1, 3, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07020. -/
noncomputable def v07020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 9 ⟨6, 922, 1, 3, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07021. -/
noncomputable def v07021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 10 ⟨6, 922, 1, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07022. -/
noncomputable def v07022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 11 ⟨6, 922, 1, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07023. -/
noncomputable def v07023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 12 ⟨6, 922, 1, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07024. -/
noncomputable def v07024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 13 ⟨6, 922, 1, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07025. -/
noncomputable def v07025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 14 ⟨6, 922, 1, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07026. -/
noncomputable def v07026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 15 ⟨6, 922, 1, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07027. -/
noncomputable def v07027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 16 ⟨6, 922, 1, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07028. -/
noncomputable def v07028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 17 ⟨6, 922, 1, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07029. -/
noncomputable def v07029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 18 ⟨6, 922, 1, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07030. -/
noncomputable def v07030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 19 ⟨6, 922, 1, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07031. -/
noncomputable def v07031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 20 ⟨6, 922, 1, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07032. -/
noncomputable def v07032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 21 ⟨6, 922, 1, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07033. -/
noncomputable def v07033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 22 ⟨6, 922, 1, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07034. -/
noncomputable def v07034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 23 ⟨6, 922, 1, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07035. -/
noncomputable def v07035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 24 ⟨6, 922, 1, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07036. -/
noncomputable def v07036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 25 ⟨6, 922, 1, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07037. -/
noncomputable def v07037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 26 ⟨6, 922, 3, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07038. -/
noncomputable def v07038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 27 ⟨6, 922, 3, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07039. -/
noncomputable def v07039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 28 ⟨6, 922, 3, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07040. -/
noncomputable def v07040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 29 ⟨6, 922, 3, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07041. -/
noncomputable def v07041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 30 ⟨6, 922, 3, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07042. -/
noncomputable def v07042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 31 ⟨6, 922, 3, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07043. -/
noncomputable def v07043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 32 ⟨6, 922, 3, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07044. -/
noncomputable def v07044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 33 ⟨6, 922, 3, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07045. -/
noncomputable def v07045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 34 ⟨6, 922, 3, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07046. -/
noncomputable def v07046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 35 ⟨6, 922, 3, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07047. -/
noncomputable def v07047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 36 ⟨6, 922, 3, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07048. -/
noncomputable def v07048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 37 ⟨6, 922, 3, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07049. -/
noncomputable def v07049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 38 ⟨6, 922, 3, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07050. -/
noncomputable def v07050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 39 ⟨6, 922, 3, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07051. -/
noncomputable def v07051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 40 ⟨6, 922, 3, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07052. -/
noncomputable def v07052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 41 ⟨6, 922, 3, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07053. -/
noncomputable def v07053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 42 ⟨6, 922, 3, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07054. -/
noncomputable def v07054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 43 ⟨6, 922, 3, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07055. -/
noncomputable def v07055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 44 ⟨6, 922, 3, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07056. -/
noncomputable def v07056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 45 ⟨6, 922, 3, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07057. -/
noncomputable def v07057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 46 ⟨6, 922, 3, 8, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07058. -/
noncomputable def v07058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 47 ⟨6, 922, 3, 8, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07059. -/
noncomputable def v07059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 48 ⟨6, 922, 3, 8, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07060. -/
noncomputable def v07060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 49 ⟨6, 922, 3, 8, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07061. -/
noncomputable def v07061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 50 ⟨6, 922, 3, 8, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07062. -/
noncomputable def v07062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 51 ⟨6, 922, 3, 8, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07063. -/
noncomputable def v07063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 52 ⟨6, 922, 3, 8, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07064. -/
noncomputable def v07064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 53 ⟨6, 922, 3, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07065. -/
noncomputable def v07065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 54 ⟨6, 922, 3, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07066. -/
noncomputable def v07066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 55 ⟨6, 922, 3, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07067. -/
noncomputable def v07067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 56 ⟨6, 922, 3, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07068. -/
noncomputable def v07068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 57 ⟨6, 922, 3, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07069. -/
noncomputable def v07069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 58 ⟨6, 922, 3, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07070. -/
noncomputable def v07070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 59 ⟨6, 922, 3, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07071. -/
noncomputable def v07071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 60 ⟨6, 922, 7, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07072. -/
noncomputable def v07072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 61 ⟨6, 922, 7, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07073. -/
noncomputable def v07073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 62 ⟨6, 922, 7, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07074. -/
noncomputable def v07074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 63 ⟨6, 922, 7, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07075. -/
noncomputable def v07075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 64 ⟨6, 922, 7, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07076. -/
noncomputable def v07076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 65 ⟨6, 922, 7, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07077. -/
noncomputable def v07077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 66 ⟨6, 922, 7, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07078. -/
noncomputable def v07078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 67 ⟨6, 922, 7, 8, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07079. -/
noncomputable def v07079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 68 ⟨6, 922, 7, 8, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07080. -/
noncomputable def v07080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 69 ⟨6, 922, 7, 8, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07081. -/
noncomputable def v07081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 70 ⟨6, 922, 7, 8, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07082. -/
noncomputable def v07082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 71 ⟨6, 922, 7, 8, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07083. -/
noncomputable def v07083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 72 ⟨6, 922, 7, 8, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07084. -/
noncomputable def v07084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 73 ⟨6, 922, 7, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07085. -/
noncomputable def v07085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 74 ⟨6, 922, 7, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07086. -/
noncomputable def v07086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 75 ⟨6, 922, 7, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07087. -/
noncomputable def v07087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 76 ⟨6, 922, 7, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07088. -/
noncomputable def v07088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 77 ⟨6, 922, 7, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07089. -/
noncomputable def v07089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 78 ⟨6, 922, 7, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07090. -/
noncomputable def v07090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 79 ⟨6, 922, 7, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07091. -/
noncomputable def v07091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 80 ⟨6, 922, 9, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07092. -/
noncomputable def v07092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 81 ⟨6, 922, 9, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07093. -/
noncomputable def v07093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 82 ⟨6, 922, 9, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07094. -/
noncomputable def v07094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 83 ⟨6, 922, 9, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07095. -/
noncomputable def v07095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 84 ⟨6, 922, 9, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07096. -/
noncomputable def v07096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys922
    EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid 85 ⟨6, 922, 9, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07097. -/
noncomputable def v07097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 0 ⟨6, 923, 0, 0, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07098. -/
noncomputable def v07098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 1 ⟨6, 923, 0, 0, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07099. -/
noncomputable def v07099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 2 ⟨6, 923, 0, 0, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07100. -/
noncomputable def v07100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 3 ⟨6, 923, 0, 0, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07101. -/
noncomputable def v07101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 4 ⟨6, 923, 0, 0, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07102. -/
noncomputable def v07102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 5 ⟨6, 923, 0, 0, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07103. -/
noncomputable def v07103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 6 ⟨6, 923, 0, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07104. -/
noncomputable def v07104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 7 ⟨6, 923, 0, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07105. -/
noncomputable def v07105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 8 ⟨6, 923, 0, 1, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07106. -/
noncomputable def v07106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 9 ⟨6, 923, 0, 1, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07107. -/
noncomputable def v07107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 10 ⟨6, 923, 0, 1, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07108. -/
noncomputable def v07108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 11 ⟨6, 923, 0, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07109. -/
noncomputable def v07109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 12 ⟨6, 923, 0, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07110. -/
noncomputable def v07110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 13 ⟨6, 923, 0, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07111. -/
noncomputable def v07111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 14 ⟨6, 923, 0, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07112. -/
noncomputable def v07112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 15 ⟨6, 923, 0, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07113. -/
noncomputable def v07113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 16 ⟨6, 923, 0, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07114. -/
noncomputable def v07114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 17 ⟨6, 923, 0, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07115. -/
noncomputable def v07115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 18 ⟨6, 923, 0, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07116. -/
noncomputable def v07116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 19 ⟨6, 923, 0, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07117. -/
noncomputable def v07117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 20 ⟨6, 923, 0, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07118. -/
noncomputable def v07118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 21 ⟨6, 923, 0, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07119. -/
noncomputable def v07119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 22 ⟨6, 923, 0, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07120. -/
noncomputable def v07120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 23 ⟨6, 923, 0, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07121. -/
noncomputable def v07121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 24 ⟨6, 923, 0, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07122. -/
noncomputable def v07122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 25 ⟨6, 923, 0, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07123. -/
noncomputable def v07123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 26 ⟨6, 923, 0, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07124. -/
noncomputable def v07124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 27 ⟨6, 923, 0, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07125. -/
noncomputable def v07125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 28 ⟨6, 923, 0, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07126. -/
noncomputable def v07126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 29 ⟨6, 923, 0, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07127. -/
noncomputable def v07127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 30 ⟨6, 923, 0, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07128. -/
noncomputable def v07128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 31 ⟨6, 923, 0, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07129. -/
noncomputable def v07129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 32 ⟨6, 923, 1, 1, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07130. -/
noncomputable def v07130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 33 ⟨6, 923, 1, 1, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07131. -/
noncomputable def v07131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 34 ⟨6, 923, 1, 1, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07132. -/
noncomputable def v07132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 35 ⟨6, 923, 1, 1, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07133. -/
noncomputable def v07133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 36 ⟨6, 923, 1, 1, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07134. -/
noncomputable def v07134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 37 ⟨6, 923, 1, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07135. -/
noncomputable def v07135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 38 ⟨6, 923, 1, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07136. -/
noncomputable def v07136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 39 ⟨6, 923, 1, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07137. -/
noncomputable def v07137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 40 ⟨6, 923, 1, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07138. -/
noncomputable def v07138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 41 ⟨6, 923, 1, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07139. -/
noncomputable def v07139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 42 ⟨6, 923, 1, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07140. -/
noncomputable def v07140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 43 ⟨6, 923, 1, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07141. -/
noncomputable def v07141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 44 ⟨6, 923, 1, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07142. -/
noncomputable def v07142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 45 ⟨6, 923, 1, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07143. -/
noncomputable def v07143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 46 ⟨6, 923, 1, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07144. -/
noncomputable def v07144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 47 ⟨6, 923, 1, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07145. -/
noncomputable def v07145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 48 ⟨6, 923, 1, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07146. -/
noncomputable def v07146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 49 ⟨6, 923, 1, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07147. -/
noncomputable def v07147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 50 ⟨6, 923, 1, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07148. -/
noncomputable def v07148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 51 ⟨6, 923, 1, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07149. -/
noncomputable def v07149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 52 ⟨6, 923, 1, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07150. -/
noncomputable def v07150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 53 ⟨6, 923, 1, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07151. -/
noncomputable def v07151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 54 ⟨6, 923, 1, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07152. -/
noncomputable def v07152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 55 ⟨6, 923, 1, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07153. -/
noncomputable def v07153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 56 ⟨6, 923, 1, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07154. -/
noncomputable def v07154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 57 ⟨6, 923, 1, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07155. -/
noncomputable def v07155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 58 ⟨6, 923, 3, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07156. -/
noncomputable def v07156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 59 ⟨6, 923, 3, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07157. -/
noncomputable def v07157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 60 ⟨6, 923, 3, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07158. -/
noncomputable def v07158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 61 ⟨6, 923, 3, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07159. -/
noncomputable def v07159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 62 ⟨6, 923, 3, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07160. -/
noncomputable def v07160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 63 ⟨6, 923, 3, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07161. -/
noncomputable def v07161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 64 ⟨6, 923, 3, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07162. -/
noncomputable def v07162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 65 ⟨6, 923, 3, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07163. -/
noncomputable def v07163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 66 ⟨6, 923, 3, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07164. -/
noncomputable def v07164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 67 ⟨6, 923, 3, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07165. -/
noncomputable def v07165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 68 ⟨6, 923, 3, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07166. -/
noncomputable def v07166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 69 ⟨6, 923, 3, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07167. -/
noncomputable def v07167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 70 ⟨6, 923, 3, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07168. -/
noncomputable def v07168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 71 ⟨6, 923, 3, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07169. -/
noncomputable def v07169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 72 ⟨6, 923, 3, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07170. -/
noncomputable def v07170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 73 ⟨6, 923, 3, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07171. -/
noncomputable def v07171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 74 ⟨6, 923, 3, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07172. -/
noncomputable def v07172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 75 ⟨6, 923, 3, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07173. -/
noncomputable def v07173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 76 ⟨6, 923, 3, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07174. -/
noncomputable def v07174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 77 ⟨6, 923, 3, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07175. -/
noncomputable def v07175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 78 ⟨6, 923, 3, 8, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07176. -/
noncomputable def v07176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 79 ⟨6, 923, 3, 8, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07177. -/
noncomputable def v07177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 80 ⟨6, 923, 3, 8, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07178. -/
noncomputable def v07178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 81 ⟨6, 923, 3, 8, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07179. -/
noncomputable def v07179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 82 ⟨6, 923, 3, 8, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07180. -/
noncomputable def v07180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 83 ⟨6, 923, 3, 8, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07181. -/
noncomputable def v07181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 84 ⟨6, 923, 3, 8, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07182. -/
noncomputable def v07182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 85 ⟨6, 923, 3, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07183. -/
noncomputable def v07183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 86 ⟨6, 923, 3, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07184. -/
noncomputable def v07184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 87 ⟨6, 923, 3, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07185. -/
noncomputable def v07185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 88 ⟨6, 923, 3, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07186. -/
noncomputable def v07186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 89 ⟨6, 923, 3, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07187. -/
noncomputable def v07187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 90 ⟨6, 923, 3, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07188. -/
noncomputable def v07188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 91 ⟨6, 923, 3, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07189. -/
noncomputable def v07189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 92 ⟨6, 923, 7, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07190. -/
noncomputable def v07190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 93 ⟨6, 923, 7, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07191. -/
noncomputable def v07191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 94 ⟨6, 923, 7, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07192. -/
noncomputable def v07192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 95 ⟨6, 923, 7, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07193. -/
noncomputable def v07193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 96 ⟨6, 923, 7, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07194. -/
noncomputable def v07194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 97 ⟨6, 923, 7, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07195. -/
noncomputable def v07195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 98 ⟨6, 923, 7, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07196. -/
noncomputable def v07196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 99 ⟨6, 923, 7, 8, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07197. -/
noncomputable def v07197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 100 ⟨6, 923, 7, 8, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07198. -/
noncomputable def v07198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 101 ⟨6, 923, 7, 8, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07199. -/
noncomputable def v07199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 102 ⟨6, 923, 7, 8, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07200. -/
noncomputable def v07200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 103 ⟨6, 923, 7, 8, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07201. -/
noncomputable def v07201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 104 ⟨6, 923, 7, 8, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07202. -/
noncomputable def v07202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 105 ⟨6, 923, 7, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07203. -/
noncomputable def v07203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 106 ⟨6, 923, 7, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07204. -/
noncomputable def v07204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 107 ⟨6, 923, 7, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07205. -/
noncomputable def v07205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 108 ⟨6, 923, 7, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07206. -/
noncomputable def v07206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 109 ⟨6, 923, 7, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07207. -/
noncomputable def v07207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 110 ⟨6, 923, 7, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07208. -/
noncomputable def v07208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 111 ⟨6, 923, 7, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07209. -/
noncomputable def v07209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 112 ⟨6, 923, 9, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07210. -/
noncomputable def v07210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 113 ⟨6, 923, 9, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07211. -/
noncomputable def v07211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 114 ⟨6, 923, 9, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07212. -/
noncomputable def v07212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 115 ⟨6, 923, 9, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07213. -/
noncomputable def v07213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 116 ⟨6, 923, 9, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07214. -/
noncomputable def v07214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys923
    EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid 117 ⟨6, 923, 9, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07215. -/
noncomputable def v07215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 0 ⟨6, 926, 1, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07216. -/
noncomputable def v07216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 1 ⟨6, 926, 1, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07217. -/
noncomputable def v07217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 2 ⟨6, 926, 1, 1, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07218. -/
noncomputable def v07218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 3 ⟨6, 926, 1, 1, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07219. -/
noncomputable def v07219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 4 ⟨6, 926, 1, 1, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07220. -/
noncomputable def v07220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 5 ⟨6, 926, 1, 1, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07221. -/
noncomputable def v07221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 6 ⟨6, 926, 1, 2, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07222. -/
noncomputable def v07222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 7 ⟨6, 926, 1, 2, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07223. -/
noncomputable def v07223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 8 ⟨6, 926, 1, 2, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07224. -/
noncomputable def v07224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 9 ⟨6, 926, 1, 2, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07225. -/
noncomputable def v07225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 10 ⟨6, 926, 1, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07226. -/
noncomputable def v07226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 11 ⟨6, 926, 1, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07227. -/
noncomputable def v07227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 12 ⟨6, 926, 1, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07228. -/
noncomputable def v07228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 13 ⟨6, 926, 1, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07229. -/
noncomputable def v07229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 14 ⟨6, 926, 1, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07230. -/
noncomputable def v07230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 15 ⟨6, 926, 1, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07231. -/
noncomputable def v07231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 16 ⟨6, 926, 1, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07232. -/
noncomputable def v07232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 17 ⟨6, 926, 1, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07233. -/
noncomputable def v07233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 18 ⟨6, 926, 1, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07234. -/
noncomputable def v07234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 19 ⟨6, 926, 1, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07235. -/
noncomputable def v07235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 20 ⟨6, 926, 1, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07236. -/
noncomputable def v07236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 21 ⟨6, 926, 1, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07237. -/
noncomputable def v07237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 22 ⟨6, 926, 1, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07238. -/
noncomputable def v07238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 23 ⟨6, 926, 1, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07239. -/
noncomputable def v07239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 24 ⟨6, 926, 1, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07240. -/
noncomputable def v07240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 25 ⟨6, 926, 1, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07241. -/
noncomputable def v07241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 26 ⟨6, 926, 1, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07242. -/
noncomputable def v07242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 27 ⟨6, 926, 1, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07243. -/
noncomputable def v07243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 28 ⟨6, 926, 1, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07244. -/
noncomputable def v07244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 29 ⟨6, 926, 1, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07245. -/
noncomputable def v07245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 30 ⟨6, 926, 1, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07246. -/
noncomputable def v07246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 31 ⟨6, 926, 3, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07247. -/
noncomputable def v07247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 32 ⟨6, 926, 3, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07248. -/
noncomputable def v07248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 33 ⟨6, 926, 3, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07249. -/
noncomputable def v07249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 34 ⟨6, 926, 3, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07250. -/
noncomputable def v07250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 35 ⟨6, 926, 3, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07251. -/
noncomputable def v07251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 36 ⟨6, 926, 3, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07252. -/
noncomputable def v07252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 37 ⟨6, 926, 3, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07253. -/
noncomputable def v07253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 38 ⟨6, 926, 3, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07254. -/
noncomputable def v07254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 39 ⟨6, 926, 3, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07255. -/
noncomputable def v07255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 40 ⟨6, 926, 3, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07256. -/
noncomputable def v07256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 41 ⟨6, 926, 3, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07257. -/
noncomputable def v07257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 42 ⟨6, 926, 3, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07258. -/
noncomputable def v07258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 43 ⟨6, 926, 3, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07259. -/
noncomputable def v07259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 44 ⟨6, 926, 3, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07260. -/
noncomputable def v07260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 45 ⟨6, 926, 3, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07261. -/
noncomputable def v07261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 46 ⟨6, 926, 3, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07262. -/
noncomputable def v07262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 47 ⟨6, 926, 3, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07263. -/
noncomputable def v07263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 48 ⟨6, 926, 3, 8, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07264. -/
noncomputable def v07264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 49 ⟨6, 926, 3, 8, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07265. -/
noncomputable def v07265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 50 ⟨6, 926, 3, 8, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07266. -/
noncomputable def v07266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 51 ⟨6, 926, 3, 8, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07267. -/
noncomputable def v07267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 52 ⟨6, 926, 3, 8, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07268. -/
noncomputable def v07268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 53 ⟨6, 926, 3, 8, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07269. -/
noncomputable def v07269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 54 ⟨6, 926, 3, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07270. -/
noncomputable def v07270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 55 ⟨6, 926, 3, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07271. -/
noncomputable def v07271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 56 ⟨6, 926, 3, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07272. -/
noncomputable def v07272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 57 ⟨6, 926, 3, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07273. -/
noncomputable def v07273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 58 ⟨6, 926, 3, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07274. -/
noncomputable def v07274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 59 ⟨6, 926, 3, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07275. -/
noncomputable def v07275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 60 ⟨6, 926, 7, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07276. -/
noncomputable def v07276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 61 ⟨6, 926, 7, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07277. -/
noncomputable def v07277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 62 ⟨6, 926, 7, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07278. -/
noncomputable def v07278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 63 ⟨6, 926, 7, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07279. -/
noncomputable def v07279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 64 ⟨6, 926, 7, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07280. -/
noncomputable def v07280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 65 ⟨6, 926, 7, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07281. -/
noncomputable def v07281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 66 ⟨6, 926, 7, 8, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07282. -/
noncomputable def v07282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 67 ⟨6, 926, 7, 8, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07283. -/
noncomputable def v07283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 68 ⟨6, 926, 7, 8, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07284. -/
noncomputable def v07284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 69 ⟨6, 926, 7, 8, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07285. -/
noncomputable def v07285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 70 ⟨6, 926, 7, 8, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07286. -/
noncomputable def v07286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 71 ⟨6, 926, 7, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07287. -/
noncomputable def v07287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 72 ⟨6, 926, 7, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07288. -/
noncomputable def v07288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 73 ⟨6, 926, 7, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07289. -/
noncomputable def v07289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 74 ⟨6, 926, 7, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07290. -/
noncomputable def v07290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 75 ⟨6, 926, 7, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07291. -/
noncomputable def v07291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 76 ⟨6, 926, 7, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07292. -/
noncomputable def v07292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 77 ⟨6, 926, 9, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07293. -/
noncomputable def v07293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 78 ⟨6, 926, 9, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07294. -/
noncomputable def v07294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 79 ⟨6, 926, 9, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07295. -/
noncomputable def v07295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 80 ⟨6, 926, 9, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07296. -/
noncomputable def v07296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys926
    EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid 81 ⟨6, 926, 9, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07297. -/
noncomputable def v07297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 0 ⟨6, 927, 0, 0, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07298. -/
noncomputable def v07298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 1 ⟨6, 927, 0, 0, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07299. -/
noncomputable def v07299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 2 ⟨6, 927, 0, 0, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07300. -/
noncomputable def v07300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 3 ⟨6, 927, 0, 0, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07301. -/
noncomputable def v07301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 4 ⟨6, 927, 0, 0, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07302. -/
noncomputable def v07302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 5 ⟨6, 927, 0, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07303. -/
noncomputable def v07303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 6 ⟨6, 927, 0, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07304. -/
noncomputable def v07304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 7 ⟨6, 927, 0, 1, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07305. -/
noncomputable def v07305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 8 ⟨6, 927, 0, 1, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07306. -/
noncomputable def v07306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 9 ⟨6, 927, 0, 1, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07307. -/
noncomputable def v07307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 10 ⟨6, 927, 0, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07308. -/
noncomputable def v07308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 11 ⟨6, 927, 0, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07309. -/
noncomputable def v07309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 12 ⟨6, 927, 0, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07310. -/
noncomputable def v07310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 13 ⟨6, 927, 0, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07311. -/
noncomputable def v07311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 14 ⟨6, 927, 0, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07312. -/
noncomputable def v07312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 15 ⟨6, 927, 0, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07313. -/
noncomputable def v07313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 16 ⟨6, 927, 0, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07314. -/
noncomputable def v07314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 17 ⟨6, 927, 0, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07315. -/
noncomputable def v07315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 18 ⟨6, 927, 0, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07316. -/
noncomputable def v07316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 19 ⟨6, 927, 0, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07317. -/
noncomputable def v07317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 20 ⟨6, 927, 0, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07318. -/
noncomputable def v07318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 21 ⟨6, 927, 0, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07319. -/
noncomputable def v07319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 22 ⟨6, 927, 0, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07320. -/
noncomputable def v07320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 23 ⟨6, 927, 0, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07321. -/
noncomputable def v07321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 24 ⟨6, 927, 0, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07322. -/
noncomputable def v07322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 25 ⟨6, 927, 0, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07323. -/
noncomputable def v07323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 26 ⟨6, 927, 0, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07324. -/
noncomputable def v07324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 27 ⟨6, 927, 0, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07325. -/
noncomputable def v07325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 28 ⟨6, 927, 1, 1, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07326. -/
noncomputable def v07326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 29 ⟨6, 927, 1, 1, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07327. -/
noncomputable def v07327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 30 ⟨6, 927, 1, 1, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07328. -/
noncomputable def v07328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 31 ⟨6, 927, 1, 1, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07329. -/
noncomputable def v07329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 32 ⟨6, 927, 1, 1, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07330. -/
noncomputable def v07330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 33 ⟨6, 927, 1, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07331. -/
noncomputable def v07331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 34 ⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07332. -/
noncomputable def v07332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 35 ⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07333. -/
noncomputable def v07333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 36 ⟨6, 927, 1, 2, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07334. -/
noncomputable def v07334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 37 ⟨6, 927, 1, 2, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07335. -/
noncomputable def v07335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 38 ⟨6, 927, 1, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07336. -/
noncomputable def v07336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 39 ⟨6, 927, 1, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07337. -/
noncomputable def v07337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 40 ⟨6, 927, 1, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07338. -/
noncomputable def v07338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 41 ⟨6, 927, 1, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07339. -/
noncomputable def v07339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 42 ⟨6, 927, 1, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07340. -/
noncomputable def v07340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 43 ⟨6, 927, 1, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07341. -/
noncomputable def v07341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 44 ⟨6, 927, 1, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07342. -/
noncomputable def v07342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 45 ⟨6, 927, 1, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07343. -/
noncomputable def v07343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 46 ⟨6, 927, 1, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07344. -/
noncomputable def v07344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 47 ⟨6, 927, 1, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07345. -/
noncomputable def v07345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 48 ⟨6, 927, 1, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07346. -/
noncomputable def v07346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 49 ⟨6, 927, 1, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07347. -/
noncomputable def v07347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 50 ⟨6, 927, 1, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07348. -/
noncomputable def v07348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 51 ⟨6, 927, 1, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07349. -/
noncomputable def v07349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 52 ⟨6, 927, 1, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07350. -/
noncomputable def v07350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 53 ⟨6, 927, 1, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07351. -/
noncomputable def v07351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 54 ⟨6, 927, 1, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07352. -/
noncomputable def v07352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 55 ⟨6, 927, 1, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07353. -/
noncomputable def v07353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 56 ⟨6, 927, 1, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07354. -/
noncomputable def v07354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 57 ⟨6, 927, 1, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07355. -/
noncomputable def v07355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 58 ⟨6, 927, 1, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07356. -/
noncomputable def v07356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 59 ⟨6, 927, 3, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07357. -/
noncomputable def v07357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 60 ⟨6, 927, 3, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07358. -/
noncomputable def v07358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 61 ⟨6, 927, 3, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07359. -/
noncomputable def v07359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 62 ⟨6, 927, 3, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07360. -/
noncomputable def v07360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 63 ⟨6, 927, 3, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07361. -/
noncomputable def v07361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 64 ⟨6, 927, 3, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07362. -/
noncomputable def v07362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 65 ⟨6, 927, 3, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07363. -/
noncomputable def v07363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 66 ⟨6, 927, 3, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07364. -/
noncomputable def v07364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 67 ⟨6, 927, 3, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07365. -/
noncomputable def v07365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 68 ⟨6, 927, 3, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07366. -/
noncomputable def v07366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 69 ⟨6, 927, 3, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07367. -/
noncomputable def v07367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 70 ⟨6, 927, 3, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07368. -/
noncomputable def v07368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 71 ⟨6, 927, 3, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07369. -/
noncomputable def v07369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 72 ⟨6, 927, 3, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07370. -/
noncomputable def v07370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 73 ⟨6, 927, 3, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07371. -/
noncomputable def v07371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 74 ⟨6, 927, 3, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07372. -/
noncomputable def v07372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 75 ⟨6, 927, 3, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07373. -/
noncomputable def v07373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 76 ⟨6, 927, 3, 8, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07374. -/
noncomputable def v07374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 77 ⟨6, 927, 3, 8, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07375. -/
noncomputable def v07375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 78 ⟨6, 927, 3, 8, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07376. -/
noncomputable def v07376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 79 ⟨6, 927, 3, 8, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07377. -/
noncomputable def v07377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 80 ⟨6, 927, 3, 8, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07378. -/
noncomputable def v07378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 81 ⟨6, 927, 3, 8, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07379. -/
noncomputable def v07379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 82 ⟨6, 927, 3, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07380. -/
noncomputable def v07380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 83 ⟨6, 927, 3, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07381. -/
noncomputable def v07381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 84 ⟨6, 927, 3, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07382. -/
noncomputable def v07382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 85 ⟨6, 927, 3, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07383. -/
noncomputable def v07383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 86 ⟨6, 927, 3, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07384. -/
noncomputable def v07384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 87 ⟨6, 927, 3, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07385. -/
noncomputable def v07385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 88 ⟨6, 927, 7, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07386. -/
noncomputable def v07386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 89 ⟨6, 927, 7, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07387. -/
noncomputable def v07387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 90 ⟨6, 927, 7, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07388. -/
noncomputable def v07388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 91 ⟨6, 927, 7, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07389. -/
noncomputable def v07389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 92 ⟨6, 927, 7, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07390. -/
noncomputable def v07390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 93 ⟨6, 927, 7, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07391. -/
noncomputable def v07391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 94 ⟨6, 927, 7, 8, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07392. -/
noncomputable def v07392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 95 ⟨6, 927, 7, 8, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07393. -/
noncomputable def v07393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 96 ⟨6, 927, 7, 8, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07394. -/
noncomputable def v07394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 97 ⟨6, 927, 7, 8, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07395. -/
noncomputable def v07395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 98 ⟨6, 927, 7, 8, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07396. -/
noncomputable def v07396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 99 ⟨6, 927, 7, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07397. -/
noncomputable def v07397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 100 ⟨6, 927, 7, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07398. -/
noncomputable def v07398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 101 ⟨6, 927, 7, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07399. -/
noncomputable def v07399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 102 ⟨6, 927, 7, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07400. -/
noncomputable def v07400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 103 ⟨6, 927, 7, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07401. -/
noncomputable def v07401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 104 ⟨6, 927, 7, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07402. -/
noncomputable def v07402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 105 ⟨6, 927, 9, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07403. -/
noncomputable def v07403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 106 ⟨6, 927, 9, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07404. -/
noncomputable def v07404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 107 ⟨6, 927, 9, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07405. -/
noncomputable def v07405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 108 ⟨6, 927, 9, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07406. -/
noncomputable def v07406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys927
    EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid 109 ⟨6, 927, 9, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07407. -/
noncomputable def v07407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 0 ⟨6, 954, 1, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07408. -/
noncomputable def v07408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 1 ⟨6, 954, 1, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07409. -/
noncomputable def v07409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 2 ⟨6, 954, 1, 1, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07410. -/
noncomputable def v07410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 3 ⟨6, 954, 1, 1, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07411. -/
noncomputable def v07411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 4 ⟨6, 954, 1, 1, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07412. -/
noncomputable def v07412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 5 ⟨6, 954, 1, 1, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07413. -/
noncomputable def v07413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 6 ⟨6, 954, 1, 3, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07414. -/
noncomputable def v07414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 7 ⟨6, 954, 1, 3, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07415. -/
noncomputable def v07415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 8 ⟨6, 954, 1, 3, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07416. -/
noncomputable def v07416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 9 ⟨6, 954, 1, 3, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07417. -/
noncomputable def v07417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 10 ⟨6, 954, 1, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07418. -/
noncomputable def v07418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 11 ⟨6, 954, 1, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07419. -/
noncomputable def v07419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 12 ⟨6, 954, 1, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07420. -/
noncomputable def v07420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 13 ⟨6, 954, 1, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07421. -/
noncomputable def v07421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 14 ⟨6, 954, 1, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07422. -/
noncomputable def v07422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 15 ⟨6, 954, 1, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07423. -/
noncomputable def v07423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 16 ⟨6, 954, 1, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07424. -/
noncomputable def v07424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 17 ⟨6, 954, 1, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07425. -/
noncomputable def v07425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 18 ⟨6, 954, 1, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07426. -/
noncomputable def v07426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 19 ⟨6, 954, 1, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07427. -/
noncomputable def v07427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 20 ⟨6, 954, 1, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07428. -/
noncomputable def v07428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 21 ⟨6, 954, 1, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07429. -/
noncomputable def v07429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 22 ⟨6, 954, 1, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07430. -/
noncomputable def v07430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 23 ⟨6, 954, 1, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07431. -/
noncomputable def v07431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 24 ⟨6, 954, 1, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07432. -/
noncomputable def v07432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 25 ⟨6, 954, 1, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07433. -/
noncomputable def v07433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 26 ⟨6, 954, 1, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07434. -/
noncomputable def v07434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 27 ⟨6, 954, 1, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07435. -/
noncomputable def v07435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 28 ⟨6, 954, 1, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07436. -/
noncomputable def v07436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 29 ⟨6, 954, 1, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07437. -/
noncomputable def v07437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 30 ⟨6, 954, 1, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07438. -/
noncomputable def v07438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 31 ⟨6, 954, 3, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07439. -/
noncomputable def v07439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 32 ⟨6, 954, 3, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07440. -/
noncomputable def v07440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 33 ⟨6, 954, 3, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07441. -/
noncomputable def v07441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 34 ⟨6, 954, 3, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07442. -/
noncomputable def v07442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 35 ⟨6, 954, 3, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07443. -/
noncomputable def v07443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 36 ⟨6, 954, 3, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07444. -/
noncomputable def v07444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 37 ⟨6, 954, 3, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07445. -/
noncomputable def v07445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 38 ⟨6, 954, 3, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07446. -/
noncomputable def v07446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 39 ⟨6, 954, 3, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07447. -/
noncomputable def v07447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 40 ⟨6, 954, 3, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07448. -/
noncomputable def v07448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 41 ⟨6, 954, 3, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07449. -/
noncomputable def v07449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 42 ⟨6, 954, 3, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07450. -/
noncomputable def v07450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 43 ⟨6, 954, 3, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07451. -/
noncomputable def v07451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 44 ⟨6, 954, 3, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07452. -/
noncomputable def v07452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 45 ⟨6, 954, 3, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07453. -/
noncomputable def v07453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 46 ⟨6, 954, 3, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07454. -/
noncomputable def v07454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 47 ⟨6, 954, 3, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07455. -/
noncomputable def v07455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 48 ⟨6, 954, 3, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07456. -/
noncomputable def v07456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 49 ⟨6, 954, 3, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07457. -/
noncomputable def v07457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 50 ⟨6, 954, 3, 8, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07458. -/
noncomputable def v07458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 51 ⟨6, 954, 3, 8, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07459. -/
noncomputable def v07459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 52 ⟨6, 954, 3, 8, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07460. -/
noncomputable def v07460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 53 ⟨6, 954, 3, 8, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07461. -/
noncomputable def v07461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 54 ⟨6, 954, 3, 8, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07462. -/
noncomputable def v07462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 55 ⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07463. -/
noncomputable def v07463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 56 ⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07464. -/
noncomputable def v07464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 57 ⟨6, 954, 3, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07465. -/
noncomputable def v07465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 58 ⟨6, 954, 3, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07466. -/
noncomputable def v07466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 59 ⟨6, 954, 3, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07467. -/
noncomputable def v07467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 60 ⟨6, 954, 3, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07468. -/
noncomputable def v07468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 61 ⟨6, 954, 3, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07469. -/
noncomputable def v07469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 62 ⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07470. -/
noncomputable def v07470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 63 ⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07471. -/
noncomputable def v07471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 64 ⟨6, 954, 9, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07472. -/
noncomputable def v07472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 65 ⟨6, 954, 9, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07473. -/
noncomputable def v07473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys954
    EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid 66 ⟨6, 954, 9, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
end EN.Certificate.SharedKeys
