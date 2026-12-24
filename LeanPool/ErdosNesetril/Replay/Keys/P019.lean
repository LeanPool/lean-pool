/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The verified pattern and serialization equality for canonical key entry 09799. -/
noncomputable def v09799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 0 ⟨6, 1885, 0, 0, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09800. -/
noncomputable def v09800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 1 ⟨6, 1885, 0, 0, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09801. -/
noncomputable def v09801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 2 ⟨6, 1885, 0, 0, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09802. -/
noncomputable def v09802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 3 ⟨6, 1885, 0, 0, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09803. -/
noncomputable def v09803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 4 ⟨6, 1885, 0, 0, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09804. -/
noncomputable def v09804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 5 ⟨6, 1885, 0, 0, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09805. -/
noncomputable def v09805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 6 ⟨6, 1885, 0, 0, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09806. -/
noncomputable def v09806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 7 ⟨6, 1885, 0, 2, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09807. -/
noncomputable def v09807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 8 ⟨6, 1885, 0, 2, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09808. -/
noncomputable def v09808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 9 ⟨6, 1885, 0, 2, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09809. -/
noncomputable def v09809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 10 ⟨6, 1885, 0, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09810. -/
noncomputable def v09810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 11 ⟨6, 1885, 0, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09811. -/
noncomputable def v09811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 12 ⟨6, 1885, 0, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09812. -/
noncomputable def v09812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 13 ⟨6, 1885, 0, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09813. -/
noncomputable def v09813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 14 ⟨6, 1885, 0, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09814. -/
noncomputable def v09814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 15 ⟨6, 1885, 0, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09815. -/
noncomputable def v09815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 16 ⟨6, 1885, 0, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09816. -/
noncomputable def v09816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 17 ⟨6, 1885, 0, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09817. -/
noncomputable def v09817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 18 ⟨6, 1885, 0, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09818. -/
noncomputable def v09818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 19 ⟨6, 1885, 0, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09819. -/
noncomputable def v09819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 20 ⟨6, 1885, 0, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09820. -/
noncomputable def v09820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 21 ⟨6, 1885, 0, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09821. -/
noncomputable def v09821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 22 ⟨6, 1885, 0, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09822. -/
noncomputable def v09822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 23 ⟨6, 1885, 0, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09823. -/
noncomputable def v09823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 24 ⟨6, 1885, 0, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09824. -/
noncomputable def v09824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 25 ⟨6, 1885, 0, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09825. -/
noncomputable def v09825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 26 ⟨6, 1885, 0, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09826. -/
noncomputable def v09826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 27 ⟨6, 1885, 0, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09827. -/
noncomputable def v09827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 28 ⟨6, 1885, 0, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09828. -/
noncomputable def v09828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 29 ⟨6, 1885, 0, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09829. -/
noncomputable def v09829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 30 ⟨6, 1885, 0, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09830. -/
noncomputable def v09830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 31 ⟨6, 1885, 0, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09831. -/
noncomputable def v09831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 32 ⟨6, 1885, 0, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09832. -/
noncomputable def v09832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 33 ⟨6, 1885, 0, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09833. -/
noncomputable def v09833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 34 ⟨6, 1885, 0, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09834. -/
noncomputable def v09834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 35 ⟨6, 1885, 0, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09835. -/
noncomputable def v09835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 36 ⟨6, 1885, 0, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09836. -/
noncomputable def v09836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 37 ⟨6, 1885, 0, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09837. -/
noncomputable def v09837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 38 ⟨6, 1885, 0, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09838. -/
noncomputable def v09838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 39 ⟨6, 1885, 0, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09839. -/
noncomputable def v09839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 40 ⟨6, 1885, 0, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09840. -/
noncomputable def v09840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 41 ⟨6, 1885, 0, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09841. -/
noncomputable def v09841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 42 ⟨6, 1885, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09842. -/
noncomputable def v09842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 43 ⟨6, 1885, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09843. -/
noncomputable def v09843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 44 ⟨6, 1885, 0, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09844. -/
noncomputable def v09844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 45 ⟨6, 1885, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09845. -/
noncomputable def v09845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 46 ⟨6, 1885, 0, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09846. -/
noncomputable def v09846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 47 ⟨6, 1885, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09847. -/
noncomputable def v09847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 48 ⟨6, 1885, 0, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09848. -/
noncomputable def v09848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 49 ⟨6, 1885, 0, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09849. -/
noncomputable def v09849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 50 ⟨6, 1885, 0, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09850. -/
noncomputable def v09850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 51 ⟨6, 1885, 0, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09851. -/
noncomputable def v09851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 52 ⟨6, 1885, 0, 10, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09852. -/
noncomputable def v09852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 53 ⟨6, 1885, 0, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09853. -/
noncomputable def v09853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 54 ⟨6, 1885, 0, 10, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09854. -/
noncomputable def v09854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 55 ⟨6, 1885, 0, 10, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09855. -/
noncomputable def v09855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 56 ⟨6, 1885, 2, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09856. -/
noncomputable def v09856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 57 ⟨6, 1885, 2, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09857. -/
noncomputable def v09857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 58 ⟨6, 1885, 2, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09858. -/
noncomputable def v09858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 59 ⟨6, 1885, 2, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09859. -/
noncomputable def v09859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 60 ⟨6, 1885, 2, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09860. -/
noncomputable def v09860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 61 ⟨6, 1885, 2, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09861. -/
noncomputable def v09861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 62 ⟨6, 1885, 2, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09862. -/
noncomputable def v09862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 63 ⟨6, 1885, 2, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09863. -/
noncomputable def v09863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 64 ⟨6, 1885, 2, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09864. -/
noncomputable def v09864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 65 ⟨6, 1885, 2, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09865. -/
noncomputable def v09865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 66 ⟨6, 1885, 2, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09866. -/
noncomputable def v09866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 67 ⟨6, 1885, 2, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09867. -/
noncomputable def v09867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 68 ⟨6, 1885, 2, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09868. -/
noncomputable def v09868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 69 ⟨6, 1885, 2, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09869. -/
noncomputable def v09869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 70 ⟨6, 1885, 2, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09870. -/
noncomputable def v09870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 71 ⟨6, 1885, 2, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09871. -/
noncomputable def v09871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 72 ⟨6, 1885, 2, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09872. -/
noncomputable def v09872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 73 ⟨6, 1885, 2, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09873. -/
noncomputable def v09873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 74 ⟨6, 1885, 2, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09874. -/
noncomputable def v09874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 75 ⟨6, 1885, 2, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09875. -/
noncomputable def v09875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 76 ⟨6, 1885, 2, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09876. -/
noncomputable def v09876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 77 ⟨6, 1885, 2, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09877. -/
noncomputable def v09877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 78 ⟨6, 1885, 2, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09878. -/
noncomputable def v09878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 79 ⟨6, 1885, 2, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09879. -/
noncomputable def v09879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 80 ⟨6, 1885, 2, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09880. -/
noncomputable def v09880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 81 ⟨6, 1885, 2, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09881. -/
noncomputable def v09881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 82 ⟨6, 1885, 2, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09882. -/
noncomputable def v09882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 83 ⟨6, 1885, 2, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09883. -/
noncomputable def v09883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 84 ⟨6, 1885, 2, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09884. -/
noncomputable def v09884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 85 ⟨6, 1885, 2, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09885. -/
noncomputable def v09885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 86 ⟨6, 1885, 2, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09886. -/
noncomputable def v09886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 87 ⟨6, 1885, 2, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09887. -/
noncomputable def v09887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 88 ⟨6, 1885, 2, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09888. -/
noncomputable def v09888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 89 ⟨6, 1885, 2, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09889. -/
noncomputable def v09889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 90 ⟨6, 1885, 2, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09890. -/
noncomputable def v09890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 91 ⟨6, 1885, 2, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09891. -/
noncomputable def v09891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 92 ⟨6, 1885, 2, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09892. -/
noncomputable def v09892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 93 ⟨6, 1885, 2, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09893. -/
noncomputable def v09893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 94 ⟨6, 1885, 2, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09894. -/
noncomputable def v09894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 95 ⟨6, 1885, 2, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09895. -/
noncomputable def v09895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 96 ⟨6, 1885, 2, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09896. -/
noncomputable def v09896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 97 ⟨6, 1885, 2, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09897. -/
noncomputable def v09897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 98 ⟨6, 1885, 2, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09898. -/
noncomputable def v09898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 99 ⟨6, 1885, 2, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09899. -/
noncomputable def v09899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 100 ⟨6, 1885, 2, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09900. -/
noncomputable def v09900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 101 ⟨6, 1885, 2, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09901. -/
noncomputable def v09901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 102 ⟨6, 1885, 2, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09902. -/
noncomputable def v09902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 103 ⟨6, 1885, 2, 10, #[0, 1, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09903. -/
noncomputable def v09903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 104 ⟨6, 1885, 2, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09904. -/
noncomputable def v09904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 105 ⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09905. -/
noncomputable def v09905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 106 ⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09906. -/
noncomputable def v09906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 107 ⟨6, 1885, 3, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09907. -/
noncomputable def v09907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 108 ⟨6, 1885, 3, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09908. -/
noncomputable def v09908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 109 ⟨6, 1885, 3, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09909. -/
noncomputable def v09909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 110 ⟨6, 1885, 3, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09910. -/
noncomputable def v09910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 111 ⟨6, 1885, 3, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09911. -/
noncomputable def v09911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 112 ⟨6, 1885, 3, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09912. -/
noncomputable def v09912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 113 ⟨6, 1885, 3, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09913. -/
noncomputable def v09913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 114 ⟨6, 1885, 3, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09914. -/
noncomputable def v09914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 115 ⟨6, 1885, 3, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09915. -/
noncomputable def v09915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 116 ⟨6, 1885, 3, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09916. -/
noncomputable def v09916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 117 ⟨6, 1885, 3, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09917. -/
noncomputable def v09917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 118 ⟨6, 1885, 3, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09918. -/
noncomputable def v09918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 119 ⟨6, 1885, 3, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09919. -/
noncomputable def v09919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 120 ⟨6, 1885, 3, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09920. -/
noncomputable def v09920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 121 ⟨6, 1885, 3, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09921. -/
noncomputable def v09921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 122 ⟨6, 1885, 3, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09922. -/
noncomputable def v09922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 123 ⟨6, 1885, 3, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09923. -/
noncomputable def v09923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 124 ⟨6, 1885, 3, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09924. -/
noncomputable def v09924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 125 ⟨6, 1885, 3, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09925. -/
noncomputable def v09925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 126 ⟨6, 1885, 3, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09926. -/
noncomputable def v09926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 127 ⟨6, 1885, 3, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09927. -/
noncomputable def v09927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 128 ⟨6, 1885, 3, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09928. -/
noncomputable def v09928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 129 ⟨6, 1885, 3, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09929. -/
noncomputable def v09929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 130 ⟨6, 1885, 3, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09930. -/
noncomputable def v09930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 131 ⟨6, 1885, 3, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09931. -/
noncomputable def v09931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 132 ⟨6, 1885, 3, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09932. -/
noncomputable def v09932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 133 ⟨6, 1885, 3, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09933. -/
noncomputable def v09933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 134 ⟨6, 1885, 3, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09934. -/
noncomputable def v09934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 135 ⟨6, 1885, 3, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09935. -/
noncomputable def v09935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 136 ⟨6, 1885, 3, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09936. -/
noncomputable def v09936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 137 ⟨6, 1885, 3, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09937. -/
noncomputable def v09937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 138 ⟨6, 1885, 3, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09938. -/
noncomputable def v09938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 139 ⟨6, 1885, 3, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09939. -/
noncomputable def v09939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 140 ⟨6, 1885, 3, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09940. -/
noncomputable def v09940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 141 ⟨6, 1885, 3, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09941. -/
noncomputable def v09941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 142 ⟨6, 1885, 3, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09942. -/
noncomputable def v09942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 143 ⟨6, 1885, 3, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09943. -/
noncomputable def v09943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 144 ⟨6, 1885, 3, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09944. -/
noncomputable def v09944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 145 ⟨6, 1885, 3, 10, #[0, 1, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09945. -/
noncomputable def v09945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 146 ⟨6, 1885, 3, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09946. -/
noncomputable def v09946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 147 ⟨6, 1885, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09947. -/
noncomputable def v09947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 148 ⟨6, 1885, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09948. -/
noncomputable def v09948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 149 ⟨6, 1885, 4, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09949. -/
noncomputable def v09949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 150 ⟨6, 1885, 4, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09950. -/
noncomputable def v09950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 151 ⟨6, 1885, 4, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09951. -/
noncomputable def v09951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 152 ⟨6, 1885, 4, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09952. -/
noncomputable def v09952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 153 ⟨6, 1885, 4, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09953. -/
noncomputable def v09953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 154 ⟨6, 1885, 4, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09954. -/
noncomputable def v09954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 155 ⟨6, 1885, 4, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09955. -/
noncomputable def v09955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 156 ⟨6, 1885, 4, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09956. -/
noncomputable def v09956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 157 ⟨6, 1885, 4, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09957. -/
noncomputable def v09957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 158 ⟨6, 1885, 4, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09958. -/
noncomputable def v09958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 159 ⟨6, 1885, 4, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09959. -/
noncomputable def v09959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 160 ⟨6, 1885, 4, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09960. -/
noncomputable def v09960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 161 ⟨6, 1885, 4, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09961. -/
noncomputable def v09961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 162 ⟨6, 1885, 4, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09962. -/
noncomputable def v09962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 163 ⟨6, 1885, 4, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09963. -/
noncomputable def v09963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 164 ⟨6, 1885, 4, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09964. -/
noncomputable def v09964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 165 ⟨6, 1885, 4, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09965. -/
noncomputable def v09965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 166 ⟨6, 1885, 4, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09966. -/
noncomputable def v09966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 167 ⟨6, 1885, 4, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09967. -/
noncomputable def v09967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 168 ⟨6, 1885, 4, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09968. -/
noncomputable def v09968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 169 ⟨6, 1885, 4, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09969. -/
noncomputable def v09969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 170 ⟨6, 1885, 4, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09970. -/
noncomputable def v09970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 171 ⟨6, 1885, 4, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09971. -/
noncomputable def v09971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 172 ⟨6, 1885, 4, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09972. -/
noncomputable def v09972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 173 ⟨6, 1885, 4, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09973. -/
noncomputable def v09973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 174 ⟨6, 1885, 4, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09974. -/
noncomputable def v09974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 175 ⟨6, 1885, 4, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09975. -/
noncomputable def v09975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 176 ⟨6, 1885, 4, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09976. -/
noncomputable def v09976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 177 ⟨6, 1885, 4, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09977. -/
noncomputable def v09977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 178 ⟨6, 1885, 4, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09978. -/
noncomputable def v09978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 179 ⟨6, 1885, 4, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09979. -/
noncomputable def v09979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 180 ⟨6, 1885, 4, 10, #[0, 1, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09980. -/
noncomputable def v09980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 181 ⟨6, 1885, 4, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09981. -/
noncomputable def v09981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 182 ⟨6, 1885, 6, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09982. -/
noncomputable def v09982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 183 ⟨6, 1885, 6, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09983. -/
noncomputable def v09983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 184 ⟨6, 1885, 6, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09984. -/
noncomputable def v09984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 185 ⟨6, 1885, 6, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09985. -/
noncomputable def v09985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 186 ⟨6, 1885, 6, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09986. -/
noncomputable def v09986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 187 ⟨6, 1885, 6, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09987. -/
noncomputable def v09987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 188 ⟨6, 1885, 6, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09988. -/
noncomputable def v09988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 189 ⟨6, 1885, 6, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09989. -/
noncomputable def v09989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 190 ⟨6, 1885, 6, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09990. -/
noncomputable def v09990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 191 ⟨6, 1885, 6, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09991. -/
noncomputable def v09991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 192 ⟨6, 1885, 6, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09992. -/
noncomputable def v09992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 193 ⟨6, 1885, 6, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09993. -/
noncomputable def v09993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 194 ⟨6, 1885, 6, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09994. -/
noncomputable def v09994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 195 ⟨6, 1885, 6, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09995. -/
noncomputable def v09995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 196 ⟨6, 1885, 6, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09996. -/
noncomputable def v09996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 197 ⟨6, 1885, 6, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09997. -/
noncomputable def v09997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 198 ⟨6, 1885, 6, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09998. -/
noncomputable def v09998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 199 ⟨6, 1885, 6, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09999. -/
noncomputable def v09999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 200 ⟨6, 1885, 6, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10000. -/
noncomputable def v10000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 201 ⟨6, 1885, 6, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10001. -/
noncomputable def v10001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 202 ⟨6, 1885, 6, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10002. -/
noncomputable def v10002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 203 ⟨6, 1885, 6, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10003. -/
noncomputable def v10003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 204 ⟨6, 1885, 6, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10004. -/
noncomputable def v10004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 205 ⟨6, 1885, 6, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10005. -/
noncomputable def v10005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 206 ⟨6, 1885, 6, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10006. -/
noncomputable def v10006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 207 ⟨6, 1885, 6, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10007. -/
noncomputable def v10007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 208 ⟨6, 1885, 6, 10, #[0, 1, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10008. -/
noncomputable def v10008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 209 ⟨6, 1885, 6, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10009. -/
noncomputable def v10009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 210 ⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10010. -/
noncomputable def v10010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 211 ⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10011. -/
noncomputable def v10011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 212 ⟨6, 1885, 8, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10012. -/
noncomputable def v10012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 213 ⟨6, 1885, 8, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10013. -/
noncomputable def v10013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 214 ⟨6, 1885, 8, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10014. -/
noncomputable def v10014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 215 ⟨6, 1885, 8, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10015. -/
noncomputable def v10015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 216 ⟨6, 1885, 8, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10016. -/
noncomputable def v10016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 217 ⟨6, 1885, 8, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10017. -/
noncomputable def v10017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 218 ⟨6, 1885, 8, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10018. -/
noncomputable def v10018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 219 ⟨6, 1885, 8, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10019. -/
noncomputable def v10019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 220 ⟨6, 1885, 8, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10020. -/
noncomputable def v10020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 221 ⟨6, 1885, 8, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10021. -/
noncomputable def v10021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 222 ⟨6, 1885, 8, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10022. -/
noncomputable def v10022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 223 ⟨6, 1885, 8, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10023. -/
noncomputable def v10023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 224 ⟨6, 1885, 8, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10024. -/
noncomputable def v10024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 225 ⟨6, 1885, 8, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10025. -/
noncomputable def v10025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 226 ⟨6, 1885, 8, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10026. -/
noncomputable def v10026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 227 ⟨6, 1885, 8, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10027. -/
noncomputable def v10027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 228 ⟨6, 1885, 8, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10028. -/
noncomputable def v10028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 229 ⟨6, 1885, 8, 10, #[0, 1, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10029. -/
noncomputable def v10029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 230 ⟨6, 1885, 8, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10030. -/
noncomputable def v10030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 231 ⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10031. -/
noncomputable def v10031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 232 ⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10032. -/
noncomputable def v10032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 233 ⟨6, 1885, 9, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10033. -/
noncomputable def v10033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 234 ⟨6, 1885, 9, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10034. -/
noncomputable def v10034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 235 ⟨6, 1885, 9, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10035. -/
noncomputable def v10035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 236 ⟨6, 1885, 9, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10036. -/
noncomputable def v10036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 237 ⟨6, 1885, 9, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10037. -/
noncomputable def v10037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 238 ⟨6, 1885, 9, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10038. -/
noncomputable def v10038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 239 ⟨6, 1885, 9, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10039. -/
noncomputable def v10039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 240 ⟨6, 1885, 9, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10040. -/
noncomputable def v10040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 241 ⟨6, 1885, 9, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10041. -/
noncomputable def v10041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 242 ⟨6, 1885, 9, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10042. -/
noncomputable def v10042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 243 ⟨6, 1885, 9, 10, #[0, 1, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10043. -/
noncomputable def v10043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 244 ⟨6, 1885, 9, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10044. -/
noncomputable def v10044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 245 ⟨6, 1885, 10, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10045. -/
noncomputable def v10045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 246 ⟨6, 1885, 10, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10046. -/
noncomputable def v10046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 247 ⟨6, 1885, 10, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10047. -/
noncomputable def v10047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 248 ⟨6, 1885, 10, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10048. -/
noncomputable def v10048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 249 ⟨6, 1885, 10, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10049. -/
noncomputable def v10049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 250 ⟨6, 1885, 10, 10, #[0, 1, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10050. -/
noncomputable def v10050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1885
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid 251 ⟨6, 1885, 10, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10051. -/
noncomputable def v10051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 0 ⟨6, 1887, 0, 0, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10052. -/
noncomputable def v10052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 1 ⟨6, 1887, 0, 0, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10053. -/
noncomputable def v10053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 2 ⟨6, 1887, 0, 0, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10054. -/
noncomputable def v10054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 3 ⟨6, 1887, 0, 0, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10055. -/
noncomputable def v10055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 4 ⟨6, 1887, 0, 0, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10056. -/
noncomputable def v10056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 5 ⟨6, 1887, 0, 0, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10057. -/
noncomputable def v10057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 6 ⟨6, 1887, 0, 0, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10058. -/
noncomputable def v10058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 7 ⟨6, 1887, 0, 1, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10059. -/
noncomputable def v10059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 8 ⟨6, 1887, 0, 1, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10060. -/
noncomputable def v10060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 9 ⟨6, 1887, 0, 1, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10061. -/
noncomputable def v10061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 10 ⟨6, 1887, 0, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10062. -/
noncomputable def v10062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 11 ⟨6, 1887, 0, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10063. -/
noncomputable def v10063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 12 ⟨6, 1887, 0, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10064. -/
noncomputable def v10064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 13 ⟨6, 1887, 0, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10065. -/
noncomputable def v10065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 14 ⟨6, 1887, 0, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10066. -/
noncomputable def v10066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 15 ⟨6, 1887, 0, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10067. -/
noncomputable def v10067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 16 ⟨6, 1887, 0, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10068. -/
noncomputable def v10068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 17 ⟨6, 1887, 0, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10069. -/
noncomputable def v10069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 18 ⟨6, 1887, 0, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10070. -/
noncomputable def v10070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 19 ⟨6, 1887, 0, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10071. -/
noncomputable def v10071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 20 ⟨6, 1887, 0, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10072. -/
noncomputable def v10072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 21 ⟨6, 1887, 0, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10073. -/
noncomputable def v10073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 22 ⟨6, 1887, 0, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10074. -/
noncomputable def v10074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 23 ⟨6, 1887, 0, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10075. -/
noncomputable def v10075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 24 ⟨6, 1887, 0, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10076. -/
noncomputable def v10076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 25 ⟨6, 1887, 0, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10077. -/
noncomputable def v10077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 26 ⟨6, 1887, 0, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10078. -/
noncomputable def v10078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 27 ⟨6, 1887, 0, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10079. -/
noncomputable def v10079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 28 ⟨6, 1887, 0, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10080. -/
noncomputable def v10080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 29 ⟨6, 1887, 0, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10081. -/
noncomputable def v10081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 30 ⟨6, 1887, 0, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10082. -/
noncomputable def v10082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 31 ⟨6, 1887, 0, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10083. -/
noncomputable def v10083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 32 ⟨6, 1887, 0, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10084. -/
noncomputable def v10084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 33 ⟨6, 1887, 0, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10085. -/
noncomputable def v10085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 34 ⟨6, 1887, 0, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10086. -/
noncomputable def v10086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 35 ⟨6, 1887, 0, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10087. -/
noncomputable def v10087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 36 ⟨6, 1887, 0, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10088. -/
noncomputable def v10088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 37 ⟨6, 1887, 0, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10089. -/
noncomputable def v10089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 38 ⟨6, 1887, 0, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10090. -/
noncomputable def v10090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 39 ⟨6, 1887, 0, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10091. -/
noncomputable def v10091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 40 ⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10092. -/
noncomputable def v10092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 41 ⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10093. -/
noncomputable def v10093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 42 ⟨6, 1887, 0, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10094. -/
noncomputable def v10094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 43 ⟨6, 1887, 0, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10095. -/
noncomputable def v10095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 44 ⟨6, 1887, 0, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10096. -/
noncomputable def v10096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 45 ⟨6, 1887, 0, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10097. -/
noncomputable def v10097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 46 ⟨6, 1887, 0, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10098. -/
noncomputable def v10098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 47 ⟨6, 1887, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10099. -/
noncomputable def v10099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 48 ⟨6, 1887, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10100. -/
noncomputable def v10100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 49 ⟨6, 1887, 0, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10101. -/
noncomputable def v10101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 50 ⟨6, 1887, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10102. -/
noncomputable def v10102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 51 ⟨6, 1887, 0, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10103. -/
noncomputable def v10103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 52 ⟨6, 1887, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10104. -/
noncomputable def v10104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 53 ⟨6, 1887, 0, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10105. -/
noncomputable def v10105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 54 ⟨6, 1887, 0, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10106. -/
noncomputable def v10106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 55 ⟨6, 1887, 0, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10107. -/
noncomputable def v10107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 56 ⟨6, 1887, 0, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10108. -/
noncomputable def v10108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 57 ⟨6, 1887, 0, 10, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10109. -/
noncomputable def v10109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 58 ⟨6, 1887, 0, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10110. -/
noncomputable def v10110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 59 ⟨6, 1887, 0, 10, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10111. -/
noncomputable def v10111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 60 ⟨6, 1887, 0, 10, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10112. -/
noncomputable def v10112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 61 ⟨6, 1887, 2, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10113. -/
noncomputable def v10113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 62 ⟨6, 1887, 2, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10114. -/
noncomputable def v10114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 63 ⟨6, 1887, 2, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10115. -/
noncomputable def v10115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 64 ⟨6, 1887, 2, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10116. -/
noncomputable def v10116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 65 ⟨6, 1887, 2, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10117. -/
noncomputable def v10117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 66 ⟨6, 1887, 2, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10118. -/
noncomputable def v10118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 67 ⟨6, 1887, 2, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10119. -/
noncomputable def v10119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 68 ⟨6, 1887, 2, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10120. -/
noncomputable def v10120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 69 ⟨6, 1887, 2, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10121. -/
noncomputable def v10121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 70 ⟨6, 1887, 2, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10122. -/
noncomputable def v10122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 71 ⟨6, 1887, 2, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10123. -/
noncomputable def v10123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 72 ⟨6, 1887, 2, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10124. -/
noncomputable def v10124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 73 ⟨6, 1887, 2, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10125. -/
noncomputable def v10125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 74 ⟨6, 1887, 2, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10126. -/
noncomputable def v10126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 75 ⟨6, 1887, 2, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10127. -/
noncomputable def v10127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 76 ⟨6, 1887, 2, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10128. -/
noncomputable def v10128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 77 ⟨6, 1887, 2, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10129. -/
noncomputable def v10129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 78 ⟨6, 1887, 2, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10130. -/
noncomputable def v10130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 79 ⟨6, 1887, 2, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10131. -/
noncomputable def v10131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 80 ⟨6, 1887, 2, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10132. -/
noncomputable def v10132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 81 ⟨6, 1887, 2, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10133. -/
noncomputable def v10133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 82 ⟨6, 1887, 2, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10134. -/
noncomputable def v10134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 83 ⟨6, 1887, 2, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10135. -/
noncomputable def v10135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 84 ⟨6, 1887, 2, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10136. -/
noncomputable def v10136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 85 ⟨6, 1887, 2, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10137. -/
noncomputable def v10137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 86 ⟨6, 1887, 2, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10138. -/
noncomputable def v10138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 87 ⟨6, 1887, 3, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10139. -/
noncomputable def v10139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 88 ⟨6, 1887, 3, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10140. -/
noncomputable def v10140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 89 ⟨6, 1887, 3, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10141. -/
noncomputable def v10141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 90 ⟨6, 1887, 3, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10142. -/
noncomputable def v10142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 91 ⟨6, 1887, 3, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10143. -/
noncomputable def v10143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 92 ⟨6, 1887, 3, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10144. -/
noncomputable def v10144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 93 ⟨6, 1887, 3, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10145. -/
noncomputable def v10145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 94 ⟨6, 1887, 3, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10146. -/
noncomputable def v10146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 95 ⟨6, 1887, 3, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10147. -/
noncomputable def v10147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 96 ⟨6, 1887, 3, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10148. -/
noncomputable def v10148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 97 ⟨6, 1887, 3, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10149. -/
noncomputable def v10149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 98 ⟨6, 1887, 3, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10150. -/
noncomputable def v10150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 99 ⟨6, 1887, 3, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10151. -/
noncomputable def v10151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 100 ⟨6, 1887, 3, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10152. -/
noncomputable def v10152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 101 ⟨6, 1887, 3, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10153. -/
noncomputable def v10153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 102 ⟨6, 1887, 3, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10154. -/
noncomputable def v10154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 103 ⟨6, 1887, 3, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10155. -/
noncomputable def v10155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 104 ⟨6, 1887, 3, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10156. -/
noncomputable def v10156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 105 ⟨6, 1887, 3, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10157. -/
noncomputable def v10157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 106 ⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10158. -/
noncomputable def v10158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 107 ⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10159. -/
noncomputable def v10159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 108 ⟨6, 1887, 3, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10160. -/
noncomputable def v10160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 109 ⟨6, 1887, 3, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10161. -/
noncomputable def v10161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 110 ⟨6, 1887, 3, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10162. -/
noncomputable def v10162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 111 ⟨6, 1887, 3, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10163. -/
noncomputable def v10163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 112 ⟨6, 1887, 3, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10164. -/
noncomputable def v10164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 113 ⟨6, 1887, 3, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10165. -/
noncomputable def v10165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 114 ⟨6, 1887, 3, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10166. -/
noncomputable def v10166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 115 ⟨6, 1887, 3, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10167. -/
noncomputable def v10167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 116 ⟨6, 1887, 3, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10168. -/
noncomputable def v10168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 117 ⟨6, 1887, 3, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10169. -/
noncomputable def v10169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 118 ⟨6, 1887, 3, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10170. -/
noncomputable def v10170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 119 ⟨6, 1887, 3, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10171. -/
noncomputable def v10171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 120 ⟨6, 1887, 3, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10172. -/
noncomputable def v10172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 121 ⟨6, 1887, 3, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10173. -/
noncomputable def v10173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 122 ⟨6, 1887, 3, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10174. -/
noncomputable def v10174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 123 ⟨6, 1887, 3, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10175. -/
noncomputable def v10175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 124 ⟨6, 1887, 3, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10176. -/
noncomputable def v10176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 125 ⟨6, 1887, 3, 10, #[0, 1, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10177. -/
noncomputable def v10177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 126 ⟨6, 1887, 3, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10178. -/
noncomputable def v10178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 127 ⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10179. -/
noncomputable def v10179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 128 ⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10180. -/
noncomputable def v10180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 129 ⟨6, 1887, 6, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10181. -/
noncomputable def v10181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 130 ⟨6, 1887, 6, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10182. -/
noncomputable def v10182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 131 ⟨6, 1887, 6, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10183. -/
noncomputable def v10183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 132 ⟨6, 1887, 6, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10184. -/
noncomputable def v10184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 133 ⟨6, 1887, 6, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10185. -/
noncomputable def v10185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 134 ⟨6, 1887, 6, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10186. -/
noncomputable def v10186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 135 ⟨6, 1887, 6, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10187. -/
noncomputable def v10187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 136 ⟨6, 1887, 6, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10188. -/
noncomputable def v10188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 137 ⟨6, 1887, 6, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10189. -/
noncomputable def v10189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 138 ⟨6, 1887, 6, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10190. -/
noncomputable def v10190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 139 ⟨6, 1887, 6, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10191. -/
noncomputable def v10191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 140 ⟨6, 1887, 6, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10192. -/
noncomputable def v10192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 141 ⟨6, 1887, 6, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10193. -/
noncomputable def v10193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 142 ⟨6, 1887, 6, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10194. -/
noncomputable def v10194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 143 ⟨6, 1887, 6, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10195. -/
noncomputable def v10195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 144 ⟨6, 1887, 6, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10196. -/
noncomputable def v10196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 145 ⟨6, 1887, 6, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10197. -/
noncomputable def v10197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 146 ⟨6, 1887, 6, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10198. -/
noncomputable def v10198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 147 ⟨6, 1887, 6, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10199. -/
noncomputable def v10199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 148 ⟨6, 1887, 6, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10200. -/
noncomputable def v10200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 149 ⟨6, 1887, 6, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10201. -/
noncomputable def v10201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 150 ⟨6, 1887, 6, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10202. -/
noncomputable def v10202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 151 ⟨6, 1887, 6, 10, #[0, 1, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10203. -/
noncomputable def v10203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 152 ⟨6, 1887, 6, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10204. -/
noncomputable def v10204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 153 ⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10205. -/
noncomputable def v10205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 154 ⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10206. -/
noncomputable def v10206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 155 ⟨6, 1887, 8, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10207. -/
noncomputable def v10207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 156 ⟨6, 1887, 8, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10208. -/
noncomputable def v10208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 157 ⟨6, 1887, 8, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10209. -/
noncomputable def v10209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 158 ⟨6, 1887, 8, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10210. -/
noncomputable def v10210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 159 ⟨6, 1887, 8, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10211. -/
noncomputable def v10211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 160 ⟨6, 1887, 8, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10212. -/
noncomputable def v10212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 161 ⟨6, 1887, 8, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10213. -/
noncomputable def v10213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 162 ⟨6, 1887, 8, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10214. -/
noncomputable def v10214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 163 ⟨6, 1887, 8, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10215. -/
noncomputable def v10215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1887
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid 164 ⟨6, 1887, 8, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10216. -/
noncomputable def v10216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 0 ⟨6, 1915, 0, 0, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10217. -/
noncomputable def v10217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 1 ⟨6, 1915, 0, 0, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10218. -/
noncomputable def v10218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 2 ⟨6, 1915, 0, 0, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10219. -/
noncomputable def v10219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 3 ⟨6, 1915, 0, 0, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10220. -/
noncomputable def v10220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 4 ⟨6, 1915, 0, 0, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10221. -/
noncomputable def v10221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 5 ⟨6, 1915, 0, 1, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10222. -/
noncomputable def v10222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 6 ⟨6, 1915, 0, 1, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10223. -/
noncomputable def v10223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 7 ⟨6, 1915, 0, 1, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10224. -/
noncomputable def v10224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 8 ⟨6, 1915, 0, 1, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10225. -/
noncomputable def v10225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 9 ⟨6, 1915, 0, 1, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10226. -/
noncomputable def v10226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 10 ⟨6, 1915, 0, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10227. -/
noncomputable def v10227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 11 ⟨6, 1915, 0, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10228. -/
noncomputable def v10228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 12 ⟨6, 1915, 0, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10229. -/
noncomputable def v10229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 13 ⟨6, 1915, 0, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10230. -/
noncomputable def v10230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 14 ⟨6, 1915, 0, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10231. -/
noncomputable def v10231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 15 ⟨6, 1915, 0, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10232. -/
noncomputable def v10232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 16 ⟨6, 1915, 0, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10233. -/
noncomputable def v10233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 17 ⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10234. -/
noncomputable def v10234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 18 ⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10235. -/
noncomputable def v10235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 19 ⟨6, 1915, 0, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10236. -/
noncomputable def v10236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 20 ⟨6, 1915, 0, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10237. -/
noncomputable def v10237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 21 ⟨6, 1915, 0, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10238. -/
noncomputable def v10238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 22 ⟨6, 1915, 0, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10239. -/
noncomputable def v10239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 23 ⟨6, 1915, 0, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10240. -/
noncomputable def v10240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 24 ⟨6, 1915, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10241. -/
noncomputable def v10241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 25 ⟨6, 1915, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10242. -/
noncomputable def v10242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 26 ⟨6, 1915, 0, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10243. -/
noncomputable def v10243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 27 ⟨6, 1915, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10244. -/
noncomputable def v10244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 28 ⟨6, 1915, 0, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10245. -/
noncomputable def v10245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 29 ⟨6, 1915, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10246. -/
noncomputable def v10246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 30 ⟨6, 1915, 0, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10247. -/
noncomputable def v10247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 31 ⟨6, 1915, 3, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10248. -/
noncomputable def v10248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 32 ⟨6, 1915, 3, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10249. -/
noncomputable def v10249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 33 ⟨6, 1915, 3, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10250. -/
noncomputable def v10250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 34 ⟨6, 1915, 3, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10251. -/
noncomputable def v10251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 35 ⟨6, 1915, 3, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10252. -/
noncomputable def v10252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 36 ⟨6, 1915, 3, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10253. -/
noncomputable def v10253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 37 ⟨6, 1915, 3, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10254. -/
noncomputable def v10254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 38 ⟨6, 1915, 3, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10255. -/
noncomputable def v10255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 39 ⟨6, 1915, 3, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10256. -/
noncomputable def v10256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 40 ⟨6, 1915, 3, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10257. -/
noncomputable def v10257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 41 ⟨6, 1915, 3, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10258. -/
noncomputable def v10258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 42 ⟨6, 1915, 3, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10259. -/
noncomputable def v10259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 43 ⟨6, 1915, 3, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10260. -/
noncomputable def v10260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 44 ⟨6, 1915, 3, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10261. -/
noncomputable def v10261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 45 ⟨6, 1915, 3, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10262. -/
noncomputable def v10262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 46 ⟨6, 1915, 3, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10263. -/
noncomputable def v10263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 47 ⟨6, 1915, 3, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10264. -/
noncomputable def v10264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 48 ⟨6, 1915, 3, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10265. -/
noncomputable def v10265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 49 ⟨6, 1915, 3, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10266. -/
noncomputable def v10266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 50 ⟨6, 1915, 3, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10267. -/
noncomputable def v10267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 51 ⟨6, 1915, 3, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10268. -/
noncomputable def v10268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 52 ⟨6, 1915, 3, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10269. -/
noncomputable def v10269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 53 ⟨6, 1915, 3, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10270. -/
noncomputable def v10270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 54 ⟨6, 1915, 3, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10271. -/
noncomputable def v10271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 55 ⟨6, 1915, 3, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10272. -/
noncomputable def v10272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 56 ⟨6, 1915, 3, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10273. -/
noncomputable def v10273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 57 ⟨6, 1915, 3, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10274. -/
noncomputable def v10274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 58 ⟨6, 1915, 3, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10275. -/
noncomputable def v10275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1915
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid 59 ⟨6, 1915, 3, 10, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10276. -/
noncomputable def v10276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 0 ⟨6, 1916, 2, 2, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10277. -/
noncomputable def v10277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 1 ⟨6, 1916, 2, 2, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10278. -/
noncomputable def v10278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 2 ⟨6, 1916, 2, 2, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10279. -/
noncomputable def v10279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 3 ⟨6, 1916, 2, 2, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10280. -/
noncomputable def v10280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 4 ⟨6, 1916, 2, 2, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10281. -/
noncomputable def v10281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 5 ⟨6, 1916, 2, 3, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10282. -/
noncomputable def v10282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 6 ⟨6, 1916, 2, 3, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10283. -/
noncomputable def v10283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 7 ⟨6, 1916, 2, 3, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10284. -/
noncomputable def v10284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 8 ⟨6, 1916, 2, 3, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10285. -/
noncomputable def v10285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 9 ⟨6, 1916, 2, 3, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10286. -/
noncomputable def v10286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 10 ⟨6, 1916, 2, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10287. -/
noncomputable def v10287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 11 ⟨6, 1916, 2, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10288. -/
noncomputable def v10288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 12 ⟨6, 1916, 2, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10289. -/
noncomputable def v10289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 13 ⟨6, 1916, 2, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10290. -/
noncomputable def v10290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 14 ⟨6, 1916, 2, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10291. -/
noncomputable def v10291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 15 ⟨6, 1916, 2, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10292. -/
noncomputable def v10292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 16 ⟨6, 1916, 2, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10293. -/
noncomputable def v10293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 17 ⟨6, 1916, 2, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10294. -/
noncomputable def v10294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 18 ⟨6, 1916, 2, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10295. -/
noncomputable def v10295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 19 ⟨6, 1916, 2, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10296. -/
noncomputable def v10296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 20 ⟨6, 1916, 2, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10297. -/
noncomputable def v10297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 21 ⟨6, 1916, 2, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10298. -/
noncomputable def v10298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 22 ⟨6, 1916, 2, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10299. -/
noncomputable def v10299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 23 ⟨6, 1916, 2, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10300. -/
noncomputable def v10300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 24 ⟨6, 1916, 2, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10301. -/
noncomputable def v10301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 25 ⟨6, 1916, 2, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10302. -/
noncomputable def v10302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 26 ⟨6, 1916, 2, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10303. -/
noncomputable def v10303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 27 ⟨6, 1916, 2, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10304. -/
noncomputable def v10304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 28 ⟨6, 1916, 2, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10305. -/
noncomputable def v10305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 29 ⟨6, 1916, 2, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10306. -/
noncomputable def v10306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 30 ⟨6, 1916, 2, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10307. -/
noncomputable def v10307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 31 ⟨6, 1916, 3, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10308. -/
noncomputable def v10308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 32 ⟨6, 1916, 3, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10309. -/
noncomputable def v10309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 33 ⟨6, 1916, 3, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10310. -/
noncomputable def v10310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 34 ⟨6, 1916, 3, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10311. -/
noncomputable def v10311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 35 ⟨6, 1916, 3, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10312. -/
noncomputable def v10312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 36 ⟨6, 1916, 3, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10313. -/
noncomputable def v10313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 37 ⟨6, 1916, 3, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10314. -/
noncomputable def v10314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 38 ⟨6, 1916, 3, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10315. -/
noncomputable def v10315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 39 ⟨6, 1916, 3, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10316. -/
noncomputable def v10316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 40 ⟨6, 1916, 3, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10317. -/
noncomputable def v10317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 41 ⟨6, 1916, 3, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10318. -/
noncomputable def v10318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 42 ⟨6, 1916, 3, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10319. -/
noncomputable def v10319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 43 ⟨6, 1916, 3, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10320. -/
noncomputable def v10320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 44 ⟨6, 1916, 3, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10321. -/
noncomputable def v10321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 45 ⟨6, 1916, 3, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10322. -/
noncomputable def v10322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 46 ⟨6, 1916, 3, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10323. -/
noncomputable def v10323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 47 ⟨6, 1916, 3, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10324. -/
noncomputable def v10324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 48 ⟨6, 1916, 3, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10325. -/
noncomputable def v10325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 49 ⟨6, 1916, 3, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10326. -/
noncomputable def v10326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 50 ⟨6, 1916, 3, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10327. -/
noncomputable def v10327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 51 ⟨6, 1916, 3, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10328. -/
noncomputable def v10328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 52 ⟨6, 1916, 3, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10329. -/
noncomputable def v10329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 53 ⟨6, 1916, 3, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10330. -/
noncomputable def v10330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 54 ⟨6, 1916, 3, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10331. -/
noncomputable def v10331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 55 ⟨6, 1916, 3, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10332. -/
noncomputable def v10332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 56 ⟨6, 1916, 3, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10333. -/
noncomputable def v10333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 57 ⟨6, 1916, 3, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10334. -/
noncomputable def v10334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 58 ⟨6, 1916, 3, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10335. -/
noncomputable def v10335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 59 ⟨6, 1916, 3, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10336. -/
noncomputable def v10336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 60 ⟨6, 1916, 3, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10337. -/
noncomputable def v10337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 61 ⟨6, 1916, 3, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10338. -/
noncomputable def v10338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 62 ⟨6, 1916, 3, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10339. -/
noncomputable def v10339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 63 ⟨6, 1916, 3, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10340. -/
noncomputable def v10340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 64 ⟨6, 1916, 3, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10341. -/
noncomputable def v10341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 65 ⟨6, 1916, 3, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10342. -/
noncomputable def v10342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 66 ⟨6, 1916, 3, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10343. -/
noncomputable def v10343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 67 ⟨6, 1916, 3, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10344. -/
noncomputable def v10344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 68 ⟨6, 1916, 3, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10345. -/
noncomputable def v10345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 69 ⟨6, 1916, 3, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10346. -/
noncomputable def v10346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 70 ⟨6, 1916, 3, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10347. -/
noncomputable def v10347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 71 ⟨6, 1916, 3, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10348. -/
noncomputable def v10348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 72 ⟨6, 1916, 3, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10349. -/
noncomputable def v10349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 73 ⟨6, 1916, 3, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10350. -/
noncomputable def v10350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 74 ⟨6, 1916, 3, 10, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10351. -/
noncomputable def v10351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 75 ⟨6, 1916, 3, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10352. -/
noncomputable def v10352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 76 ⟨6, 1916, 3, 10, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10353. -/
noncomputable def v10353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 77 ⟨6, 1916, 3, 10, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10354. -/
noncomputable def v10354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 78 ⟨6, 1916, 5, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10355. -/
noncomputable def v10355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 79 ⟨6, 1916, 5, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10356. -/
noncomputable def v10356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 80 ⟨6, 1916, 5, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10357. -/
noncomputable def v10357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 81 ⟨6, 1916, 5, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10358. -/
noncomputable def v10358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 82 ⟨6, 1916, 5, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10359. -/
noncomputable def v10359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 83 ⟨6, 1916, 5, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10360. -/
noncomputable def v10360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 84 ⟨6, 1916, 5, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10361. -/
noncomputable def v10361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 85 ⟨6, 1916, 5, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10362. -/
noncomputable def v10362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 86 ⟨6, 1916, 5, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10363. -/
noncomputable def v10363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 87 ⟨6, 1916, 5, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10364. -/
noncomputable def v10364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 88 ⟨6, 1916, 5, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10365. -/
noncomputable def v10365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 89 ⟨6, 1916, 5, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10366. -/
noncomputable def v10366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 90 ⟨6, 1916, 5, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10367. -/
noncomputable def v10367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 91 ⟨6, 1916, 5, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10368. -/
noncomputable def v10368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 92 ⟨6, 1916, 5, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10369. -/
noncomputable def v10369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 93 ⟨6, 1916, 5, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10370. -/
noncomputable def v10370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 94 ⟨6, 1916, 5, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10371. -/
noncomputable def v10371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 95 ⟨6, 1916, 5, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10372. -/
noncomputable def v10372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 96 ⟨6, 1916, 5, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10373. -/
noncomputable def v10373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 97 ⟨6, 1916, 6, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10374. -/
noncomputable def v10374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 98 ⟨6, 1916, 6, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10375. -/
noncomputable def v10375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 99 ⟨6, 1916, 6, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10376. -/
noncomputable def v10376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 100 ⟨6, 1916, 6, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10377. -/
noncomputable def v10377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 101 ⟨6, 1916, 6, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10378. -/
noncomputable def v10378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 102 ⟨6, 1916, 6, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10379. -/
noncomputable def v10379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 103 ⟨6, 1916, 6, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10380. -/
noncomputable def v10380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 104 ⟨6, 1916, 6, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10381. -/
noncomputable def v10381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 105 ⟨6, 1916, 6, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10382. -/
noncomputable def v10382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 106 ⟨6, 1916, 6, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10383. -/
noncomputable def v10383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 107 ⟨6, 1916, 6, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10384. -/
noncomputable def v10384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 108 ⟨6, 1916, 6, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10385. -/
noncomputable def v10385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 109 ⟨6, 1916, 6, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10386. -/
noncomputable def v10386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 110 ⟨6, 1916, 6, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10387. -/
noncomputable def v10387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 111 ⟨6, 1916, 6, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10388. -/
noncomputable def v10388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 112 ⟨6, 1916, 6, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10389. -/
noncomputable def v10389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 113 ⟨6, 1916, 6, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10390. -/
noncomputable def v10390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 114 ⟨6, 1916, 6, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10391. -/
noncomputable def v10391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 115 ⟨6, 1916, 6, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10392. -/
noncomputable def v10392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 116 ⟨6, 1916, 6, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10393. -/
noncomputable def v10393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 117 ⟨6, 1916, 6, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10394. -/
noncomputable def v10394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 118 ⟨6, 1916, 6, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10395. -/
noncomputable def v10395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 119 ⟨6, 1916, 6, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10396. -/
noncomputable def v10396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 120 ⟨6, 1916, 6, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10397. -/
noncomputable def v10397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 121 ⟨6, 1916, 6, 10, #[0, 1, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10398. -/
noncomputable def v10398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 122 ⟨6, 1916, 6, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10399. -/
noncomputable def v10399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 123 ⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10400. -/
noncomputable def v10400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 124 ⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10401. -/
noncomputable def v10401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 125 ⟨6, 1916, 8, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10402. -/
noncomputable def v10402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 126 ⟨6, 1916, 8, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10403. -/
noncomputable def v10403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 127 ⟨6, 1916, 8, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10404. -/
noncomputable def v10404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 128 ⟨6, 1916, 8, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10405. -/
noncomputable def v10405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 129 ⟨6, 1916, 8, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10406. -/
noncomputable def v10406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 130 ⟨6, 1916, 8, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10407. -/
noncomputable def v10407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 131 ⟨6, 1916, 8, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10408. -/
noncomputable def v10408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 132 ⟨6, 1916, 8, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10409. -/
noncomputable def v10409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 133 ⟨6, 1916, 8, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 10410. -/
noncomputable def v10410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1916
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid 134 ⟨6, 1916, 8, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
end EN.Certificate.SharedKeys
