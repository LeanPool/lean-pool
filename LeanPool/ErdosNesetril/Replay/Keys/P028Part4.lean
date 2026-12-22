/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The canonical keys on 6 active vertices and adjacency mask 15871. -/
noncomputable def group6Mask15871 : List PatternKey := [⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    15871, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 15871, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 15871, 0, 1,
    #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 15871, 0, 1, #[0, 0, 0, 1,
    0, 0]⟩, ⟨6, 15871, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 15871, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6,
    15871, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 15871, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 15871, 0, 10,
    #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 15871, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 15871, 0, 10, #[0, 1, 0,
    0, 0, 0]⟩, ⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6,
    15871, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 15871, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 15871, 1, 1,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 15871, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 15871, 1, 2, #[0, 0, 0, 0,
    0, 0]⟩, ⟨6, 15871, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 15871, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6,
    15871, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 15871, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 15871, 1, 3,
    #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 15871, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 15871, 1, 3, #[0, 0, 0, 0,
    1, 0]⟩, ⟨6, 15871, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 15871, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    15871, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 15871, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 15871, 1, 5,
    #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 15871, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 15871, 1, 5, #[0, 1, 0, 0,
    0, 0]⟩, ⟨6, 15871, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 15871, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6,
    15871, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 15871, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 15871, 1, 7,
    #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 15871, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 15871, 1, 7, #[0, 0, 0, 0,
    1, 0]⟩, ⟨6, 15871, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    15871, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 15871, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 15871, 1,
    10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 15871, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 15871, 1, 10, #[0, 1,
    0, 0, 0, 0]⟩, ⟨6, 15871, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 0]
    ⟩, ⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 15871, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    15871, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 15871, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 15871, 1,
    12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 15871, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 15871, 10, 10, #[0, 0,
    0, 0, 0, 0]⟩, ⟨6, 15871, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 15871, 10, 10, #[0, 0, 0, 0, 1, 0
    ]⟩, ⟨6, 15871, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 15871, 10, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    15871, 10, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 15871, 10, 11, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 15871, 10,
    11, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 15871, 10, 11, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 15871, 10, 13, #[0,
    0, 0, 0, 0, 0]⟩, ⟨6, 15871, 10, 13, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 15871, 10, 13, #[0, 1, 0, 0,
    0, 0]⟩]
theorem group6_15871_valid : ∀ k ∈ group6Mask15871, ∃ K, serialize K = k :=
  sharedTargetsWithActionsOK_sound (15871 : ActiveMask 4) (ReplayMin.Minimum6.minimum _ (by
    decide +kernel)) ReplayCompact.Counts6.actions153 ReplayCompact.Counts6.actionsOK153 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 15819. -/
noncomputable def v15819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 0 ⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15820. -/
noncomputable def v15820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 1 ⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15821. -/
noncomputable def v15821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 2 ⟨6, 15871, 0, 0, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15822. -/
noncomputable def v15822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 3 ⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15823. -/
noncomputable def v15823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 4 ⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15824. -/
noncomputable def v15824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 5 ⟨6, 15871, 0, 1, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15825. -/
noncomputable def v15825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 6 ⟨6, 15871, 0, 1, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15826. -/
noncomputable def v15826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 7 ⟨6, 15871, 0, 1, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15827. -/
noncomputable def v15827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 8 ⟨6, 15871, 0, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15828. -/
noncomputable def v15828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 9 ⟨6, 15871, 0, 10, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15829. -/
noncomputable def v15829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 10 ⟨6, 15871, 0, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15830. -/
noncomputable def v15830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 11 ⟨6, 15871, 0, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15831. -/
noncomputable def v15831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 12 ⟨6, 15871, 0, 10, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15832. -/
noncomputable def v15832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 13 ⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15833. -/
noncomputable def v15833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 14 ⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15834. -/
noncomputable def v15834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 15 ⟨6, 15871, 1, 1, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15835. -/
noncomputable def v15835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 16 ⟨6, 15871, 1, 1, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15836. -/
noncomputable def v15836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 17 ⟨6, 15871, 1, 1, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15837. -/
noncomputable def v15837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 18 ⟨6, 15871, 1, 1, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15838. -/
noncomputable def v15838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 19 ⟨6, 15871, 1, 2, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15839. -/
noncomputable def v15839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 20 ⟨6, 15871, 1, 2, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15840. -/
noncomputable def v15840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 21 ⟨6, 15871, 1, 2, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15841. -/
noncomputable def v15841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 22 ⟨6, 15871, 1, 2, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15842. -/
noncomputable def v15842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 23 ⟨6, 15871, 1, 2, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15843. -/
noncomputable def v15843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 24 ⟨6, 15871, 1, 3, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15844. -/
noncomputable def v15844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 25 ⟨6, 15871, 1, 3, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15845. -/
noncomputable def v15845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 26 ⟨6, 15871, 1, 3, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15846. -/
noncomputable def v15846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 27 ⟨6, 15871, 1, 3, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15847. -/
noncomputable def v15847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 28 ⟨6, 15871, 1, 3, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15848. -/
noncomputable def v15848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 29 ⟨6, 15871, 1, 5, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15849. -/
noncomputable def v15849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 30 ⟨6, 15871, 1, 5, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15850. -/
noncomputable def v15850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 31 ⟨6, 15871, 1, 5, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15851. -/
noncomputable def v15851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 32 ⟨6, 15871, 1, 5, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15852. -/
noncomputable def v15852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 33 ⟨6, 15871, 1, 5, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15853. -/
noncomputable def v15853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 34 ⟨6, 15871, 1, 6, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15854. -/
noncomputable def v15854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 35 ⟨6, 15871, 1, 6, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15855. -/
noncomputable def v15855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 36 ⟨6, 15871, 1, 6, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15856. -/
noncomputable def v15856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 37 ⟨6, 15871, 1, 6, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15857. -/
noncomputable def v15857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 38 ⟨6, 15871, 1, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15858. -/
noncomputable def v15858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 39 ⟨6, 15871, 1, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15859. -/
noncomputable def v15859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 40 ⟨6, 15871, 1, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15860. -/
noncomputable def v15860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 41 ⟨6, 15871, 1, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15861. -/
noncomputable def v15861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 42 ⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15862. -/
noncomputable def v15862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 43 ⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15863. -/
noncomputable def v15863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 44 ⟨6, 15871, 1, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15864. -/
noncomputable def v15864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 45 ⟨6, 15871, 1, 10, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15865. -/
noncomputable def v15865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 46 ⟨6, 15871, 1, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15866. -/
noncomputable def v15866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 47 ⟨6, 15871, 1, 10, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15867. -/
noncomputable def v15867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 48 ⟨6, 15871, 1, 10, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15868. -/
noncomputable def v15868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 49 ⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15869. -/
noncomputable def v15869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 50 ⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15870. -/
noncomputable def v15870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 51 ⟨6, 15871, 1, 12, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15871. -/
noncomputable def v15871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 52 ⟨6, 15871, 1, 12, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15872. -/
noncomputable def v15872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 53 ⟨6, 15871, 1, 12, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15873. -/
noncomputable def v15873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 54 ⟨6, 15871, 1, 12, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15874. -/
noncomputable def v15874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 55 ⟨6, 15871, 1, 12, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15875. -/
noncomputable def v15875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 56 ⟨6, 15871, 10, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15876. -/
noncomputable def v15876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 57 ⟨6, 15871, 10, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15877. -/
noncomputable def v15877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 58 ⟨6, 15871, 10, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15878. -/
noncomputable def v15878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 59 ⟨6, 15871, 10, 10, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15879. -/
noncomputable def v15879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 60 ⟨6, 15871, 10, 11, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15880. -/
noncomputable def v15880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 61 ⟨6, 15871, 10, 11, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15881. -/
noncomputable def v15881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 62 ⟨6, 15871, 10, 11, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15882. -/
noncomputable def v15882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 63 ⟨6, 15871, 10, 11, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15883. -/
noncomputable def v15883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 64 ⟨6, 15871, 10, 11, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15884. -/
noncomputable def v15884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 65 ⟨6, 15871, 10, 13, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15885. -/
noncomputable def v15885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 66 ⟨6, 15871, 10, 13, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15886. -/
noncomputable def v15886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask15871 group6_15871_valid 67 ⟨6, 15871, 10, 13, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 6 active vertices and adjacency mask 16383. -/
noncomputable def group6Mask16383 : List PatternKey := [⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    16383, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 16383, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 16383, 0, 0,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 16383, 0, 1, #[0, 0, 0, 0,
    0, 1]⟩, ⟨6, 16383, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 16383, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6,
    16383, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 16383, 0, 3,
    #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 16383, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 16383, 0, 3, #[0, 0, 0, 1,
    0, 0]⟩, ⟨6, 16383, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 16383, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    16383, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 16383, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 16383, 0, 9,
    #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 16383, 0, 10, #[0, 0, 0,
    0, 0, 1]⟩, ⟨6, 16383, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 16383, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨
    6, 16383, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 16383, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 16383, 3,
    3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 16383, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 16383, 3, 3, #[0, 0, 0,
    0, 1, 0]⟩, ⟨6, 16383, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 16383, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    16383, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 16383, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 16383, 3, 4,
    #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 16383, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 16383, 3, 7, #[0, 0, 0, 0,
    0, 0]⟩, ⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 16383, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    16383, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 16383, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 16383, 3, 8,
    #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 16383, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 16383, 3, 8, #[0, 0, 0, 1,
    0, 0]⟩, ⟨6, 16383, 3, 8, #[0, 1, 0, 0, 0, 0]⟩]
theorem group6_16383_valid : ∀ k ∈ group6Mask16383, ∃ K, serialize K = k :=
  sharedTargetsWithActionsOK_sound (16383 : ActiveMask 4) (ReplayMin.Minimum6.minimum _ (by
    decide +kernel)) ReplayCompact.Counts6.actions154 ReplayCompact.Counts6.actionsOK154 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 15887. -/
noncomputable def v15887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 0 ⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15888. -/
noncomputable def v15888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 1 ⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15889. -/
noncomputable def v15889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 2 ⟨6, 16383, 0, 0, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15890. -/
noncomputable def v15890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 3 ⟨6, 16383, 0, 0, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15891. -/
noncomputable def v15891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 4 ⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15892. -/
noncomputable def v15892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 5 ⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15893. -/
noncomputable def v15893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 6 ⟨6, 16383, 0, 1, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15894. -/
noncomputable def v15894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 7 ⟨6, 16383, 0, 1, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15895. -/
noncomputable def v15895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 8 ⟨6, 16383, 0, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15896. -/
noncomputable def v15896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 9 ⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15897. -/
noncomputable def v15897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 10 ⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15898. -/
noncomputable def v15898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 11 ⟨6, 16383, 0, 3, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15899. -/
noncomputable def v15899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 12 ⟨6, 16383, 0, 3, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15900. -/
noncomputable def v15900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 13 ⟨6, 16383, 0, 3, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15901. -/
noncomputable def v15901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 14 ⟨6, 16383, 0, 3, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15902. -/
noncomputable def v15902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 15 ⟨6, 16383, 0, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15903. -/
noncomputable def v15903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 16 ⟨6, 16383, 0, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15904. -/
noncomputable def v15904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 17 ⟨6, 16383, 0, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15905. -/
noncomputable def v15905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 18 ⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15906. -/
noncomputable def v15906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 19 ⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15907. -/
noncomputable def v15907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 20 ⟨6, 16383, 0, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15908. -/
noncomputable def v15908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 21 ⟨6, 16383, 0, 10, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15909. -/
noncomputable def v15909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 22 ⟨6, 16383, 0, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15910. -/
noncomputable def v15910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 23 ⟨6, 16383, 0, 10, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15911. -/
noncomputable def v15911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 24 ⟨6, 16383, 3, 3, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15912. -/
noncomputable def v15912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 25 ⟨6, 16383, 3, 3, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15913. -/
noncomputable def v15913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 26 ⟨6, 16383, 3, 3, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15914. -/
noncomputable def v15914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 27 ⟨6, 16383, 3, 3, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15915. -/
noncomputable def v15915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 28 ⟨6, 16383, 3, 3, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15916. -/
noncomputable def v15916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 29 ⟨6, 16383, 3, 4, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15917. -/
noncomputable def v15917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 30 ⟨6, 16383, 3, 4, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15918. -/
noncomputable def v15918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 31 ⟨6, 16383, 3, 4, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15919. -/
noncomputable def v15919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 32 ⟨6, 16383, 3, 4, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15920. -/
noncomputable def v15920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 33 ⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15921. -/
noncomputable def v15921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 34 ⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15922. -/
noncomputable def v15922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 35 ⟨6, 16383, 3, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15923. -/
noncomputable def v15923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 36 ⟨6, 16383, 3, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15924. -/
noncomputable def v15924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 37 ⟨6, 16383, 3, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15925. -/
noncomputable def v15925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 38 ⟨6, 16383, 3, 8, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15926. -/
noncomputable def v15926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 39 ⟨6, 16383, 3, 8, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15927. -/
noncomputable def v15927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 40 ⟨6, 16383, 3, 8, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15928. -/
noncomputable def v15928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask16383 group6_16383_valid 41 ⟨6, 16383, 3, 8, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The canonical keys on 6 active vertices and adjacency mask 32767. -/
noncomputable def group6Mask32767 : List PatternKey := [⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    32767, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 32767, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 32767, 0, 1,
    #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 32767, 0, 1, #[0, 0, 1, 0,
    0, 0]⟩, ⟨6, 32767, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    32767, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 32767, 0, 9, #[0, 0, 0, 1, 0, 0]⟩]
theorem group6_32767_valid : ∀ k ∈ group6Mask32767, ∃ K, serialize K = k :=
  sharedTargetsWithActionsOK_sound (32767 : ActiveMask 4) (ReplayMin.Minimum6.minimum _ (by
    decide +kernel)) ReplayCompact.Counts6.actions155 ReplayCompact.Counts6.actionsOK155 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 15929. -/
noncomputable def v15929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask32767 group6_32767_valid 0 ⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15930. -/
noncomputable def v15930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask32767 group6_32767_valid 1 ⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15931. -/
noncomputable def v15931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask32767 group6_32767_valid 2 ⟨6, 32767, 0, 0, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15932. -/
noncomputable def v15932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask32767 group6_32767_valid 3 ⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15933. -/
noncomputable def v15933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask32767 group6_32767_valid 4 ⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15934. -/
noncomputable def v15934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask32767 group6_32767_valid 5 ⟨6, 32767, 0, 1, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15935. -/
noncomputable def v15935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask32767 group6_32767_valid 6 ⟨6, 32767, 0, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15936. -/
noncomputable def v15936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask32767 group6_32767_valid 7 ⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15937. -/
noncomputable def v15937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask32767 group6_32767_valid 8 ⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15938. -/
noncomputable def v15938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask32767 group6_32767_valid 9 ⟨6, 32767, 0, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
end EN.Certificate.SharedKeys
