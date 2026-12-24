/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The verified pattern and serialization equality for canonical key entry 03787. -/
noncomputable def v03787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys31
    EN.Certificate.ReplayCatalogueKeys.Size6.keys31_valid 0 ⟨6, 31, 0, 0, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03788. -/
noncomputable def v03788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys31
    EN.Certificate.ReplayCatalogueKeys.Size6.keys31_valid 1 ⟨6, 31, 0, 0, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03789. -/
noncomputable def v03789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys31
    EN.Certificate.ReplayCatalogueKeys.Size6.keys31_valid 2 ⟨6, 31, 0, 0, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03790. -/
noncomputable def v03790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys31
    EN.Certificate.ReplayCatalogueKeys.Size6.keys31_valid 3 ⟨6, 31, 0, 0, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03791. -/
noncomputable def v03791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys31
    EN.Certificate.ReplayCatalogueKeys.Size6.keys31_valid 4 ⟨6, 31, 0, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03792. -/
noncomputable def v03792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys31
    EN.Certificate.ReplayCatalogueKeys.Size6.keys31_valid 5 ⟨6, 31, 0, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03793. -/
noncomputable def v03793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys31
    EN.Certificate.ReplayCatalogueKeys.Size6.keys31_valid 6 ⟨6, 31, 0, 1, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03794. -/
noncomputable def v03794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys31
    EN.Certificate.ReplayCatalogueKeys.Size6.keys31_valid 7 ⟨6, 31, 0, 1, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03795. -/
noncomputable def v03795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 0 ⟨6, 61, 0, 0, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03796. -/
noncomputable def v03796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 1 ⟨6, 61, 0, 0, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03797. -/
noncomputable def v03797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 2 ⟨6, 61, 0, 0, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03798. -/
noncomputable def v03798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 3 ⟨6, 61, 0, 0, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03799. -/
noncomputable def v03799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 4 ⟨6, 61, 0, 0, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03800. -/
noncomputable def v03800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 5 ⟨6, 61, 0, 2, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03801. -/
noncomputable def v03801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 6 ⟨6, 61, 0, 2, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03802. -/
noncomputable def v03802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 7 ⟨6, 61, 0, 2, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03803. -/
noncomputable def v03803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 8 ⟨6, 61, 0, 2, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03804. -/
noncomputable def v03804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 9 ⟨6, 61, 0, 2, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03805. -/
noncomputable def v03805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 10 ⟨6, 61, 0, 2, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03806. -/
noncomputable def v03806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 11 ⟨6, 61, 0, 5, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03807. -/
noncomputable def v03807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 12 ⟨6, 61, 0, 5, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03808. -/
noncomputable def v03808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 13 ⟨6, 61, 0, 5, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03809. -/
noncomputable def v03809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 14 ⟨6, 61, 0, 5, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03810. -/
noncomputable def v03810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 15 ⟨6, 61, 0, 5, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03811. -/
noncomputable def v03811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 16 ⟨6, 61, 2, 2, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03812. -/
noncomputable def v03812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 17 ⟨6, 61, 2, 2, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03813. -/
noncomputable def v03813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 18 ⟨6, 61, 2, 2, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03814. -/
noncomputable def v03814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 19 ⟨6, 61, 2, 2, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03815. -/
noncomputable def v03815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 20 ⟨6, 61, 2, 2, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03816. -/
noncomputable def v03816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 21 ⟨6, 61, 2, 2, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03817. -/
noncomputable def v03817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 22 ⟨6, 61, 2, 3, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03818. -/
noncomputable def v03818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 23 ⟨6, 61, 2, 3, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03819. -/
noncomputable def v03819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 24 ⟨6, 61, 2, 3, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03820. -/
noncomputable def v03820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 25 ⟨6, 61, 2, 3, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03821. -/
noncomputable def v03821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 26 ⟨6, 61, 2, 3, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03822. -/
noncomputable def v03822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 27 ⟨6, 61, 2, 3, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03823. -/
noncomputable def v03823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 28 ⟨6, 61, 2, 5, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03824. -/
noncomputable def v03824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 29 ⟨6, 61, 2, 5, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03825. -/
noncomputable def v03825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 30 ⟨6, 61, 2, 5, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03826. -/
noncomputable def v03826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 31 ⟨6, 61, 2, 5, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03827. -/
noncomputable def v03827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 32 ⟨6, 61, 2, 5, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03828. -/
noncomputable def v03828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 33 ⟨6, 61, 2, 5, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03829. -/
noncomputable def v03829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 34 ⟨6, 61, 5, 5, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03830. -/
noncomputable def v03830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 35 ⟨6, 61, 5, 5, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03831. -/
noncomputable def v03831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 36 ⟨6, 61, 5, 5, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03832. -/
noncomputable def v03832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 37 ⟨6, 61, 5, 5, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03833. -/
noncomputable def v03833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys61
    EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid 38 ⟨6, 61, 5, 5, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03834. -/
noncomputable def v03834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 0 ⟨6, 63, 0, 0, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03835. -/
noncomputable def v03835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 1 ⟨6, 63, 0, 0, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03836. -/
noncomputable def v03836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 2 ⟨6, 63, 0, 0, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03837. -/
noncomputable def v03837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 3 ⟨6, 63, 0, 0, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03838. -/
noncomputable def v03838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 4 ⟨6, 63, 0, 0, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03839. -/
noncomputable def v03839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 5 ⟨6, 63, 0, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03840. -/
noncomputable def v03840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 6 ⟨6, 63, 0, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03841. -/
noncomputable def v03841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 7 ⟨6, 63, 0, 1, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03842. -/
noncomputable def v03842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 8 ⟨6, 63, 0, 1, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03843. -/
noncomputable def v03843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 9 ⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03844. -/
noncomputable def v03844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 10 ⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03845. -/
noncomputable def v03845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 11 ⟨6, 63, 0, 2, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03846. -/
noncomputable def v03846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 12 ⟨6, 63, 0, 2, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03847. -/
noncomputable def v03847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 13 ⟨6, 63, 0, 2, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03848. -/
noncomputable def v03848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 14 ⟨6, 63, 0, 2, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03849. -/
noncomputable def v03849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 15 ⟨6, 63, 0, 5, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03850. -/
noncomputable def v03850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 16 ⟨6, 63, 0, 5, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03851. -/
noncomputable def v03851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 17 ⟨6, 63, 0, 5, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03852. -/
noncomputable def v03852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 18 ⟨6, 63, 0, 5, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03853. -/
noncomputable def v03853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 19 ⟨6, 63, 0, 5, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03854. -/
noncomputable def v03854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 20 ⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03855. -/
noncomputable def v03855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 21 ⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03856. -/
noncomputable def v03856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 22 ⟨6, 63, 2, 2, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03857. -/
noncomputable def v03857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 23 ⟨6, 63, 2, 2, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03858. -/
noncomputable def v03858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 24 ⟨6, 63, 2, 2, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03859. -/
noncomputable def v03859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 25 ⟨6, 63, 2, 3, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03860. -/
noncomputable def v03860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 26 ⟨6, 63, 2, 3, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03861. -/
noncomputable def v03861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 27 ⟨6, 63, 2, 3, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03862. -/
noncomputable def v03862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 28 ⟨6, 63, 2, 3, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03863. -/
noncomputable def v03863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 29 ⟨6, 63, 2, 3, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03864. -/
noncomputable def v03864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 30 ⟨6, 63, 2, 5, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03865. -/
noncomputable def v03865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 31 ⟨6, 63, 2, 5, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03866. -/
noncomputable def v03866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 32 ⟨6, 63, 2, 5, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03867. -/
noncomputable def v03867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 33 ⟨6, 63, 2, 5, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03868. -/
noncomputable def v03868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 34 ⟨6, 63, 2, 5, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03869. -/
noncomputable def v03869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 35 ⟨6, 63, 5, 5, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03870. -/
noncomputable def v03870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 36 ⟨6, 63, 5, 5, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03871. -/
noncomputable def v03871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 37 ⟨6, 63, 5, 5, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03872. -/
noncomputable def v03872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys63
    EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid 38 ⟨6, 63, 5, 5, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03873. -/
noncomputable def v03873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys121
    EN.Certificate.ReplayCatalogueKeys.Size6.keys121_valid 0 ⟨6, 121, 0, 0, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03874. -/
noncomputable def v03874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys121
    EN.Certificate.ReplayCatalogueKeys.Size6.keys121_valid 1 ⟨6, 121, 0, 0, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03875. -/
noncomputable def v03875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys121
    EN.Certificate.ReplayCatalogueKeys.Size6.keys121_valid 2 ⟨6, 121, 0, 0, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03876. -/
noncomputable def v03876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys121
    EN.Certificate.ReplayCatalogueKeys.Size6.keys121_valid 3 ⟨6, 121, 0, 3, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03877. -/
noncomputable def v03877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys121
    EN.Certificate.ReplayCatalogueKeys.Size6.keys121_valid 4 ⟨6, 121, 0, 3, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03878. -/
noncomputable def v03878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys121
    EN.Certificate.ReplayCatalogueKeys.Size6.keys121_valid 5 ⟨6, 121, 0, 3, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03879. -/
noncomputable def v03879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys121
    EN.Certificate.ReplayCatalogueKeys.Size6.keys121_valid 6 ⟨6, 121, 0, 3, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03880. -/
noncomputable def v03880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys121
    EN.Certificate.ReplayCatalogueKeys.Size6.keys121_valid 7 ⟨6, 121, 0, 3, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03881. -/
noncomputable def v03881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys121
    EN.Certificate.ReplayCatalogueKeys.Size6.keys121_valid 8 ⟨6, 121, 0, 3, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03882. -/
noncomputable def v03882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys121
    EN.Certificate.ReplayCatalogueKeys.Size6.keys121_valid 9 ⟨6, 121, 3, 3, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03883. -/
noncomputable def v03883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys121
    EN.Certificate.ReplayCatalogueKeys.Size6.keys121_valid 10 ⟨6, 121, 3, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03884. -/
noncomputable def v03884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys121
    EN.Certificate.ReplayCatalogueKeys.Size6.keys121_valid 11 ⟨6, 121, 3, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03885. -/
noncomputable def v03885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys121
    EN.Certificate.ReplayCatalogueKeys.Size6.keys121_valid 12 ⟨6, 121, 3, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03886. -/
noncomputable def v03886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys121
    EN.Certificate.ReplayCatalogueKeys.Size6.keys121_valid 13 ⟨6, 121, 3, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03887. -/
noncomputable def v03887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys121
    EN.Certificate.ReplayCatalogueKeys.Size6.keys121_valid 14 ⟨6, 121, 3, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03888. -/
noncomputable def v03888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys121
    EN.Certificate.ReplayCatalogueKeys.Size6.keys121_valid 15 ⟨6, 121, 3, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03889. -/
noncomputable def v03889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys121
    EN.Certificate.ReplayCatalogueKeys.Size6.keys121_valid 16 ⟨6, 121, 3, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03890. -/
noncomputable def v03890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys121
    EN.Certificate.ReplayCatalogueKeys.Size6.keys121_valid 17 ⟨6, 121, 3, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03891. -/
noncomputable def v03891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys121
    EN.Certificate.ReplayCatalogueKeys.Size6.keys121_valid 18 ⟨6, 121, 3, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03892. -/
noncomputable def v03892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys121
    EN.Certificate.ReplayCatalogueKeys.Size6.keys121_valid 19 ⟨6, 121, 3, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03893. -/
noncomputable def v03893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys121
    EN.Certificate.ReplayCatalogueKeys.Size6.keys121_valid 20 ⟨6, 121, 3, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03894. -/
noncomputable def v03894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys121
    EN.Certificate.ReplayCatalogueKeys.Size6.keys121_valid 21 ⟨6, 121, 3, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03895. -/
noncomputable def v03895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys121
    EN.Certificate.ReplayCatalogueKeys.Size6.keys121_valid 22 ⟨6, 121, 3, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03896. -/
noncomputable def v03896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys121
    EN.Certificate.ReplayCatalogueKeys.Size6.keys121_valid 23 ⟨6, 121, 3, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03897. -/
noncomputable def v03897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 0 ⟨6, 122, 1, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03898. -/
noncomputable def v03898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 1 ⟨6, 122, 1, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03899. -/
noncomputable def v03899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 2 ⟨6, 122, 1, 1, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03900. -/
noncomputable def v03900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 3 ⟨6, 122, 1, 1, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03901. -/
noncomputable def v03901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 4 ⟨6, 122, 1, 1, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03902. -/
noncomputable def v03902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 5 ⟨6, 122, 1, 1, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03903. -/
noncomputable def v03903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 6 ⟨6, 122, 1, 3, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03904. -/
noncomputable def v03904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 7 ⟨6, 122, 1, 3, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03905. -/
noncomputable def v03905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 8 ⟨6, 122, 1, 3, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03906. -/
noncomputable def v03906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 9 ⟨6, 122, 1, 3, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03907. -/
noncomputable def v03907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 10 ⟨6, 122, 1, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03908. -/
noncomputable def v03908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 11 ⟨6, 122, 1, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03909. -/
noncomputable def v03909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 12 ⟨6, 122, 1, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03910. -/
noncomputable def v03910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 13 ⟨6, 122, 1, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03911. -/
noncomputable def v03911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 14 ⟨6, 122, 1, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03912. -/
noncomputable def v03912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 15 ⟨6, 122, 1, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03913. -/
noncomputable def v03913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 16 ⟨6, 122, 1, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03914. -/
noncomputable def v03914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 17 ⟨6, 122, 1, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03915. -/
noncomputable def v03915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 18 ⟨6, 122, 1, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03916. -/
noncomputable def v03916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 19 ⟨6, 122, 1, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03917. -/
noncomputable def v03917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 20 ⟨6, 122, 1, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03918. -/
noncomputable def v03918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 21 ⟨6, 122, 1, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03919. -/
noncomputable def v03919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 22 ⟨6, 122, 1, 6, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03920. -/
noncomputable def v03920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 23 ⟨6, 122, 1, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03921. -/
noncomputable def v03921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 24 ⟨6, 122, 1, 6, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03922. -/
noncomputable def v03922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 25 ⟨6, 122, 3, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03923. -/
noncomputable def v03923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 26 ⟨6, 122, 3, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03924. -/
noncomputable def v03924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 27 ⟨6, 122, 3, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03925. -/
noncomputable def v03925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 28 ⟨6, 122, 3, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03926. -/
noncomputable def v03926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 29 ⟨6, 122, 3, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03927. -/
noncomputable def v03927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 30 ⟨6, 122, 3, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03928. -/
noncomputable def v03928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 31 ⟨6, 122, 3, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03929. -/
noncomputable def v03929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 32 ⟨6, 122, 3, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03930. -/
noncomputable def v03930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 33 ⟨6, 122, 3, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03931. -/
noncomputable def v03931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 34 ⟨6, 122, 3, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03932. -/
noncomputable def v03932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 35 ⟨6, 122, 3, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03933. -/
noncomputable def v03933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 36 ⟨6, 122, 3, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03934. -/
noncomputable def v03934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 37 ⟨6, 122, 3, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03935. -/
noncomputable def v03935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 38 ⟨6, 122, 3, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03936. -/
noncomputable def v03936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 39 ⟨6, 122, 3, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03937. -/
noncomputable def v03937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 40 ⟨6, 122, 3, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03938. -/
noncomputable def v03938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 41 ⟨6, 122, 3, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03939. -/
noncomputable def v03939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 42 ⟨6, 122, 3, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03940. -/
noncomputable def v03940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 43 ⟨6, 122, 3, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03941. -/
noncomputable def v03941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 44 ⟨6, 122, 3, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03942. -/
noncomputable def v03942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 45 ⟨6, 122, 3, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03943. -/
noncomputable def v03943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 46 ⟨6, 122, 3, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03944. -/
noncomputable def v03944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 47 ⟨6, 122, 3, 6, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03945. -/
noncomputable def v03945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 48 ⟨6, 122, 3, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03946. -/
noncomputable def v03946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 49 ⟨6, 122, 3, 6, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03947. -/
noncomputable def v03947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 50 ⟨6, 122, 3, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03948. -/
noncomputable def v03948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 51 ⟨6, 122, 3, 6, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03949. -/
noncomputable def v03949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 52 ⟨6, 122, 5, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03950. -/
noncomputable def v03950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 53 ⟨6, 122, 5, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03951. -/
noncomputable def v03951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 54 ⟨6, 122, 5, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03952. -/
noncomputable def v03952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 55 ⟨6, 122, 5, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03953. -/
noncomputable def v03953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 56 ⟨6, 122, 5, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03954. -/
noncomputable def v03954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 57 ⟨6, 122, 5, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03955. -/
noncomputable def v03955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 58 ⟨6, 122, 5, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03956. -/
noncomputable def v03956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 59 ⟨6, 122, 5, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03957. -/
noncomputable def v03957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 60 ⟨6, 122, 5, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03958. -/
noncomputable def v03958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 61 ⟨6, 122, 5, 6, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03959. -/
noncomputable def v03959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 62 ⟨6, 122, 5, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03960. -/
noncomputable def v03960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 63 ⟨6, 122, 5, 6, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03961. -/
noncomputable def v03961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 64 ⟨6, 122, 6, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03962. -/
noncomputable def v03962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 65 ⟨6, 122, 6, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03963. -/
noncomputable def v03963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 66 ⟨6, 122, 6, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03964. -/
noncomputable def v03964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 67 ⟨6, 122, 6, 6, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03965. -/
noncomputable def v03965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 68 ⟨6, 122, 6, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03966. -/
noncomputable def v03966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys122
    EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid 69 ⟨6, 122, 6, 6, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03967. -/
noncomputable def v03967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 0 ⟨6, 123, 0, 0, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03968. -/
noncomputable def v03968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 1 ⟨6, 123, 0, 0, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03969. -/
noncomputable def v03969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 2 ⟨6, 123, 0, 0, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03970. -/
noncomputable def v03970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 3 ⟨6, 123, 0, 0, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03971. -/
noncomputable def v03971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 4 ⟨6, 123, 0, 0, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03972. -/
noncomputable def v03972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 5 ⟨6, 123, 0, 0, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03973. -/
noncomputable def v03973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 6 ⟨6, 123, 0, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03974. -/
noncomputable def v03974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 7 ⟨6, 123, 0, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03975. -/
noncomputable def v03975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 8 ⟨6, 123, 0, 1, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03976. -/
noncomputable def v03976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 9 ⟨6, 123, 0, 1, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03977. -/
noncomputable def v03977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 10 ⟨6, 123, 0, 1, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03978. -/
noncomputable def v03978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 11 ⟨6, 123, 0, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03979. -/
noncomputable def v03979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 12 ⟨6, 123, 0, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03980. -/
noncomputable def v03980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 13 ⟨6, 123, 0, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03981. -/
noncomputable def v03981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 14 ⟨6, 123, 0, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03982. -/
noncomputable def v03982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 15 ⟨6, 123, 0, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03983. -/
noncomputable def v03983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 16 ⟨6, 123, 0, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03984. -/
noncomputable def v03984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 17 ⟨6, 123, 0, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03985. -/
noncomputable def v03985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 18 ⟨6, 123, 0, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03986. -/
noncomputable def v03986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 19 ⟨6, 123, 0, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03987. -/
noncomputable def v03987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 20 ⟨6, 123, 0, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03988. -/
noncomputable def v03988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 21 ⟨6, 123, 0, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03989. -/
noncomputable def v03989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 22 ⟨6, 123, 0, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03990. -/
noncomputable def v03990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 23 ⟨6, 123, 0, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03991. -/
noncomputable def v03991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 24 ⟨6, 123, 0, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03992. -/
noncomputable def v03992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 25 ⟨6, 123, 0, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03993. -/
noncomputable def v03993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 26 ⟨6, 123, 0, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03994. -/
noncomputable def v03994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 27 ⟨6, 123, 0, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03995. -/
noncomputable def v03995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 28 ⟨6, 123, 0, 6, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03996. -/
noncomputable def v03996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 29 ⟨6, 123, 0, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03997. -/
noncomputable def v03997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 30 ⟨6, 123, 0, 6, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03998. -/
noncomputable def v03998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 31 ⟨6, 123, 1, 1, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 03999. -/
noncomputable def v03999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 32 ⟨6, 123, 1, 1, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04000. -/
noncomputable def v04000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 33 ⟨6, 123, 1, 1, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04001. -/
noncomputable def v04001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 34 ⟨6, 123, 1, 1, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04002. -/
noncomputable def v04002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 35 ⟨6, 123, 1, 1, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04003. -/
noncomputable def v04003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 36 ⟨6, 123, 1, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04004. -/
noncomputable def v04004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 37 ⟨6, 123, 1, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04005. -/
noncomputable def v04005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 38 ⟨6, 123, 1, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04006. -/
noncomputable def v04006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 39 ⟨6, 123, 1, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04007. -/
noncomputable def v04007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 40 ⟨6, 123, 1, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04008. -/
noncomputable def v04008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 41 ⟨6, 123, 1, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04009. -/
noncomputable def v04009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 42 ⟨6, 123, 1, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04010. -/
noncomputable def v04010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 43 ⟨6, 123, 1, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04011. -/
noncomputable def v04011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 44 ⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04012. -/
noncomputable def v04012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 45 ⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04013. -/
noncomputable def v04013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 46 ⟨6, 123, 1, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04014. -/
noncomputable def v04014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 47 ⟨6, 123, 1, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04015. -/
noncomputable def v04015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 48 ⟨6, 123, 1, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04016. -/
noncomputable def v04016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 49 ⟨6, 123, 1, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04017. -/
noncomputable def v04017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 50 ⟨6, 123, 1, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04018. -/
noncomputable def v04018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 51 ⟨6, 123, 1, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04019. -/
noncomputable def v04019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 52 ⟨6, 123, 1, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04020. -/
noncomputable def v04020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 53 ⟨6, 123, 1, 6, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04021. -/
noncomputable def v04021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 54 ⟨6, 123, 1, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04022. -/
noncomputable def v04022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 55 ⟨6, 123, 1, 6, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04023. -/
noncomputable def v04023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 56 ⟨6, 123, 3, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04024. -/
noncomputable def v04024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 57 ⟨6, 123, 3, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04025. -/
noncomputable def v04025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 58 ⟨6, 123, 3, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04026. -/
noncomputable def v04026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 59 ⟨6, 123, 3, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04027. -/
noncomputable def v04027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 60 ⟨6, 123, 3, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04028. -/
noncomputable def v04028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 61 ⟨6, 123, 3, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04029. -/
noncomputable def v04029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 62 ⟨6, 123, 3, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04030. -/
noncomputable def v04030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 63 ⟨6, 123, 3, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04031. -/
noncomputable def v04031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 64 ⟨6, 123, 3, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04032. -/
noncomputable def v04032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 65 ⟨6, 123, 3, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04033. -/
noncomputable def v04033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 66 ⟨6, 123, 3, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04034. -/
noncomputable def v04034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 67 ⟨6, 123, 3, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04035. -/
noncomputable def v04035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 68 ⟨6, 123, 3, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04036. -/
noncomputable def v04036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 69 ⟨6, 123, 3, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04037. -/
noncomputable def v04037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 70 ⟨6, 123, 3, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04038. -/
noncomputable def v04038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 71 ⟨6, 123, 3, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04039. -/
noncomputable def v04039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 72 ⟨6, 123, 3, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04040. -/
noncomputable def v04040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 73 ⟨6, 123, 3, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04041. -/
noncomputable def v04041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 74 ⟨6, 123, 3, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04042. -/
noncomputable def v04042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 75 ⟨6, 123, 3, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04043. -/
noncomputable def v04043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 76 ⟨6, 123, 3, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04044. -/
noncomputable def v04044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 77 ⟨6, 123, 3, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04045. -/
noncomputable def v04045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 78 ⟨6, 123, 3, 6, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04046. -/
noncomputable def v04046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 79 ⟨6, 123, 3, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04047. -/
noncomputable def v04047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 80 ⟨6, 123, 3, 6, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04048. -/
noncomputable def v04048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 81 ⟨6, 123, 3, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04049. -/
noncomputable def v04049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 82 ⟨6, 123, 3, 6, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04050. -/
noncomputable def v04050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 83 ⟨6, 123, 5, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04051. -/
noncomputable def v04051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 84 ⟨6, 123, 5, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04052. -/
noncomputable def v04052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 85 ⟨6, 123, 5, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04053. -/
noncomputable def v04053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 86 ⟨6, 123, 5, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04054. -/
noncomputable def v04054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 87 ⟨6, 123, 5, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04055. -/
noncomputable def v04055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 88 ⟨6, 123, 5, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04056. -/
noncomputable def v04056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 89 ⟨6, 123, 5, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04057. -/
noncomputable def v04057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 90 ⟨6, 123, 5, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04058. -/
noncomputable def v04058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 91 ⟨6, 123, 5, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04059. -/
noncomputable def v04059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 92 ⟨6, 123, 5, 6, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04060. -/
noncomputable def v04060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 93 ⟨6, 123, 5, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04061. -/
noncomputable def v04061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 94 ⟨6, 123, 5, 6, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04062. -/
noncomputable def v04062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 95 ⟨6, 123, 6, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04063. -/
noncomputable def v04063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 96 ⟨6, 123, 6, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04064. -/
noncomputable def v04064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 97 ⟨6, 123, 6, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04065. -/
noncomputable def v04065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 98 ⟨6, 123, 6, 6, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04066. -/
noncomputable def v04066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 99 ⟨6, 123, 6, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04067. -/
noncomputable def v04067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys123
    EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid 100 ⟨6, 123, 6, 6, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04068. -/
noncomputable def v04068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 0 ⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04069. -/
noncomputable def v04069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 1 ⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04070. -/
noncomputable def v04070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 2 ⟨6, 126, 1, 1, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04071. -/
noncomputable def v04071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 3 ⟨6, 126, 1, 1, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04072. -/
noncomputable def v04072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 4 ⟨6, 126, 1, 1, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04073. -/
noncomputable def v04073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 5 ⟨6, 126, 1, 1, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04074. -/
noncomputable def v04074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 6 ⟨6, 126, 1, 2, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04075. -/
noncomputable def v04075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 7 ⟨6, 126, 1, 2, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04076. -/
noncomputable def v04076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 8 ⟨6, 126, 1, 2, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04077. -/
noncomputable def v04077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 9 ⟨6, 126, 1, 2, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04078. -/
noncomputable def v04078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 10 ⟨6, 126, 1, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04079. -/
noncomputable def v04079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 11 ⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04080. -/
noncomputable def v04080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 12 ⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04081. -/
noncomputable def v04081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 13 ⟨6, 126, 1, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04082. -/
noncomputable def v04082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 14 ⟨6, 126, 1, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04083. -/
noncomputable def v04083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 15 ⟨6, 126, 1, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04084. -/
noncomputable def v04084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 16 ⟨6, 126, 1, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04085. -/
noncomputable def v04085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 17 ⟨6, 126, 1, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04086. -/
noncomputable def v04086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 18 ⟨6, 126, 1, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04087. -/
noncomputable def v04087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 19 ⟨6, 126, 1, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04088. -/
noncomputable def v04088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 20 ⟨6, 126, 1, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04089. -/
noncomputable def v04089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 21 ⟨6, 126, 1, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04090. -/
noncomputable def v04090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 22 ⟨6, 126, 1, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04091. -/
noncomputable def v04091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 23 ⟨6, 126, 1, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04092. -/
noncomputable def v04092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 24 ⟨6, 126, 1, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04093. -/
noncomputable def v04093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 25 ⟨6, 126, 1, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04094. -/
noncomputable def v04094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 26 ⟨6, 126, 1, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04095. -/
noncomputable def v04095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 27 ⟨6, 126, 1, 6, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04096. -/
noncomputable def v04096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 28 ⟨6, 126, 1, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04097. -/
noncomputable def v04097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 29 ⟨6, 126, 1, 6, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04098. -/
noncomputable def v04098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 30 ⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04099. -/
noncomputable def v04099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 31 ⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04100. -/
noncomputable def v04100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 32 ⟨6, 126, 3, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04101. -/
noncomputable def v04101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 33 ⟨6, 126, 3, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04102. -/
noncomputable def v04102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 34 ⟨6, 126, 3, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04103. -/
noncomputable def v04103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 35 ⟨6, 126, 3, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04104. -/
noncomputable def v04104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 36 ⟨6, 126, 3, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04105. -/
noncomputable def v04105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 37 ⟨6, 126, 3, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04106. -/
noncomputable def v04106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 38 ⟨6, 126, 3, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04107. -/
noncomputable def v04107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 39 ⟨6, 126, 3, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04108. -/
noncomputable def v04108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 40 ⟨6, 126, 3, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04109. -/
noncomputable def v04109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 41 ⟨6, 126, 3, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04110. -/
noncomputable def v04110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 42 ⟨6, 126, 3, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04111. -/
noncomputable def v04111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 43 ⟨6, 126, 3, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04112. -/
noncomputable def v04112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 44 ⟨6, 126, 3, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04113. -/
noncomputable def v04113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 45 ⟨6, 126, 3, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04114. -/
noncomputable def v04114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 46 ⟨6, 126, 3, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04115. -/
noncomputable def v04115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 47 ⟨6, 126, 3, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04116. -/
noncomputable def v04116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 48 ⟨6, 126, 5, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04117. -/
noncomputable def v04117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 49 ⟨6, 126, 5, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04118. -/
noncomputable def v04118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 50 ⟨6, 126, 5, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04119. -/
noncomputable def v04119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 51 ⟨6, 126, 5, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04120. -/
noncomputable def v04120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 52 ⟨6, 126, 5, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04121. -/
noncomputable def v04121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 53 ⟨6, 126, 5, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04122. -/
noncomputable def v04122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 54 ⟨6, 126, 5, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04123. -/
noncomputable def v04123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 55 ⟨6, 126, 5, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04124. -/
noncomputable def v04124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 56 ⟨6, 126, 5, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04125. -/
noncomputable def v04125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 57 ⟨6, 126, 5, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04126. -/
noncomputable def v04126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys126
    EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid 58 ⟨6, 126, 5, 6, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04127. -/
noncomputable def v04127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 0 ⟨6, 127, 0, 0, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04128. -/
noncomputable def v04128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 1 ⟨6, 127, 0, 0, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04129. -/
noncomputable def v04129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 2 ⟨6, 127, 0, 0, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04130. -/
noncomputable def v04130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 3 ⟨6, 127, 0, 0, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04131. -/
noncomputable def v04131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 4 ⟨6, 127, 0, 0, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04132. -/
noncomputable def v04132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 5 ⟨6, 127, 0, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04133. -/
noncomputable def v04133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 6 ⟨6, 127, 0, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04134. -/
noncomputable def v04134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 7 ⟨6, 127, 0, 1, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04135. -/
noncomputable def v04135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 8 ⟨6, 127, 0, 1, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04136. -/
noncomputable def v04136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 9 ⟨6, 127, 0, 1, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04137. -/
noncomputable def v04137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 10 ⟨6, 127, 0, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04138. -/
noncomputable def v04138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 11 ⟨6, 127, 0, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04139. -/
noncomputable def v04139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 12 ⟨6, 127, 0, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04140. -/
noncomputable def v04140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 13 ⟨6, 127, 0, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04141. -/
noncomputable def v04141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 14 ⟨6, 127, 0, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04142. -/
noncomputable def v04142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 15 ⟨6, 127, 0, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04143. -/
noncomputable def v04143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 16 ⟨6, 127, 0, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04144. -/
noncomputable def v04144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 17 ⟨6, 127, 0, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04145. -/
noncomputable def v04145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 18 ⟨6, 127, 0, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04146. -/
noncomputable def v04146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 19 ⟨6, 127, 0, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04147. -/
noncomputable def v04147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 20 ⟨6, 127, 0, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04148. -/
noncomputable def v04148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 21 ⟨6, 127, 0, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04149. -/
noncomputable def v04149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 22 ⟨6, 127, 0, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04150. -/
noncomputable def v04150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 23 ⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04151. -/
noncomputable def v04151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 24 ⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04152. -/
noncomputable def v04152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 25 ⟨6, 127, 1, 1, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04153. -/
noncomputable def v04153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 26 ⟨6, 127, 1, 1, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04154. -/
noncomputable def v04154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 27 ⟨6, 127, 1, 1, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04155. -/
noncomputable def v04155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 28 ⟨6, 127, 1, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04156. -/
noncomputable def v04156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 29 ⟨6, 127, 1, 2, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04157. -/
noncomputable def v04157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 30 ⟨6, 127, 1, 2, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04158. -/
noncomputable def v04158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 31 ⟨6, 127, 1, 2, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04159. -/
noncomputable def v04159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 32 ⟨6, 127, 1, 2, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04160. -/
noncomputable def v04160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 33 ⟨6, 127, 1, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04161. -/
noncomputable def v04161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 34 ⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04162. -/
noncomputable def v04162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 35 ⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04163. -/
noncomputable def v04163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 36 ⟨6, 127, 1, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04164. -/
noncomputable def v04164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 37 ⟨6, 127, 1, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04165. -/
noncomputable def v04165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 38 ⟨6, 127, 1, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04166. -/
noncomputable def v04166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 39 ⟨6, 127, 1, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04167. -/
noncomputable def v04167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 40 ⟨6, 127, 1, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04168. -/
noncomputable def v04168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 41 ⟨6, 127, 1, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04169. -/
noncomputable def v04169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 42 ⟨6, 127, 1, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04170. -/
noncomputable def v04170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 43 ⟨6, 127, 1, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04171. -/
noncomputable def v04171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 44 ⟨6, 127, 1, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04172. -/
noncomputable def v04172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 45 ⟨6, 127, 1, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04173. -/
noncomputable def v04173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 46 ⟨6, 127, 1, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04174. -/
noncomputable def v04174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 47 ⟨6, 127, 1, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04175. -/
noncomputable def v04175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 48 ⟨6, 127, 1, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04176. -/
noncomputable def v04176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 49 ⟨6, 127, 1, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04177. -/
noncomputable def v04177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 50 ⟨6, 127, 1, 6, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04178. -/
noncomputable def v04178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 51 ⟨6, 127, 1, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04179. -/
noncomputable def v04179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 52 ⟨6, 127, 1, 6, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04180. -/
noncomputable def v04180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 53 ⟨6, 127, 3, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04181. -/
noncomputable def v04181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 54 ⟨6, 127, 3, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04182. -/
noncomputable def v04182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 55 ⟨6, 127, 3, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04183. -/
noncomputable def v04183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 56 ⟨6, 127, 3, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04184. -/
noncomputable def v04184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 57 ⟨6, 127, 3, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04185. -/
noncomputable def v04185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 58 ⟨6, 127, 3, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04186. -/
noncomputable def v04186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 59 ⟨6, 127, 3, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04187. -/
noncomputable def v04187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 60 ⟨6, 127, 3, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04188. -/
noncomputable def v04188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 61 ⟨6, 127, 3, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04189. -/
noncomputable def v04189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 62 ⟨6, 127, 3, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04190. -/
noncomputable def v04190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 63 ⟨6, 127, 3, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04191. -/
noncomputable def v04191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 64 ⟨6, 127, 3, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04192. -/
noncomputable def v04192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 65 ⟨6, 127, 3, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04193. -/
noncomputable def v04193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 66 ⟨6, 127, 3, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04194. -/
noncomputable def v04194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 67 ⟨6, 127, 3, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04195. -/
noncomputable def v04195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 68 ⟨6, 127, 3, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04196. -/
noncomputable def v04196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 69 ⟨6, 127, 3, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04197. -/
noncomputable def v04197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 70 ⟨6, 127, 3, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04198. -/
noncomputable def v04198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 71 ⟨6, 127, 5, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04199. -/
noncomputable def v04199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 72 ⟨6, 127, 5, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04200. -/
noncomputable def v04200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 73 ⟨6, 127, 5, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04201. -/
noncomputable def v04201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 74 ⟨6, 127, 5, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04202. -/
noncomputable def v04202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 75 ⟨6, 127, 5, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04203. -/
noncomputable def v04203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 76 ⟨6, 127, 5, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04204. -/
noncomputable def v04204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 77 ⟨6, 127, 5, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04205. -/
noncomputable def v04205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 78 ⟨6, 127, 5, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04206. -/
noncomputable def v04206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 79 ⟨6, 127, 5, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04207. -/
noncomputable def v04207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 80 ⟨6, 127, 5, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04208. -/
noncomputable def v04208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys127
    EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid 81 ⟨6, 127, 5, 6, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04209. -/
noncomputable def v04209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 0 ⟨6, 246, 1, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04210. -/
noncomputable def v04210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 1 ⟨6, 246, 1, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04211. -/
noncomputable def v04211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 2 ⟨6, 246, 1, 1, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04212. -/
noncomputable def v04212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 3 ⟨6, 246, 1, 1, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04213. -/
noncomputable def v04213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 4 ⟨6, 246, 1, 1, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04214. -/
noncomputable def v04214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 5 ⟨6, 246, 1, 1, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04215. -/
noncomputable def v04215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 6 ⟨6, 246, 1, 1, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04216. -/
noncomputable def v04216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 7 ⟨6, 246, 1, 2, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04217. -/
noncomputable def v04217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 8 ⟨6, 246, 1, 2, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04218. -/
noncomputable def v04218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 9 ⟨6, 246, 1, 2, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04219. -/
noncomputable def v04219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 10 ⟨6, 246, 1, 2, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04220. -/
noncomputable def v04220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 11 ⟨6, 246, 1, 2, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04221. -/
noncomputable def v04221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 12 ⟨6, 246, 1, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04222. -/
noncomputable def v04222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 13 ⟨6, 246, 1, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04223. -/
noncomputable def v04223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 14 ⟨6, 246, 1, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04224. -/
noncomputable def v04224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 15 ⟨6, 246, 1, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04225. -/
noncomputable def v04225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 16 ⟨6, 246, 1, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04226. -/
noncomputable def v04226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 17 ⟨6, 246, 1, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04227. -/
noncomputable def v04227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 18 ⟨6, 246, 1, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04228. -/
noncomputable def v04228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 19 ⟨6, 246, 1, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04229. -/
noncomputable def v04229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 20 ⟨6, 246, 1, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04230. -/
noncomputable def v04230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 21 ⟨6, 246, 1, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04231. -/
noncomputable def v04231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 22 ⟨6, 246, 1, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04232. -/
noncomputable def v04232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 23 ⟨6, 246, 1, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04233. -/
noncomputable def v04233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 24 ⟨6, 246, 1, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04234. -/
noncomputable def v04234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 25 ⟨6, 246, 1, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04235. -/
noncomputable def v04235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 26 ⟨6, 246, 1, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04236. -/
noncomputable def v04236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 27 ⟨6, 246, 1, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04237. -/
noncomputable def v04237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 28 ⟨6, 246, 1, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04238. -/
noncomputable def v04238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 29 ⟨6, 246, 1, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04239. -/
noncomputable def v04239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 30 ⟨6, 246, 1, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04240. -/
noncomputable def v04240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 31 ⟨6, 246, 1, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04241. -/
noncomputable def v04241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 32 ⟨6, 246, 1, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04242. -/
noncomputable def v04242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 33 ⟨6, 246, 1, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04243. -/
noncomputable def v04243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 34 ⟨6, 246, 1, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04244. -/
noncomputable def v04244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 35 ⟨6, 246, 1, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04245. -/
noncomputable def v04245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 36 ⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04246. -/
noncomputable def v04246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 37 ⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04247. -/
noncomputable def v04247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 38 ⟨6, 246, 4, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04248. -/
noncomputable def v04248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 39 ⟨6, 246, 4, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04249. -/
noncomputable def v04249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 40 ⟨6, 246, 4, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04250. -/
noncomputable def v04250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 41 ⟨6, 246, 4, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04251. -/
noncomputable def v04251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 42 ⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04252. -/
noncomputable def v04252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 43 ⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04253. -/
noncomputable def v04253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 44 ⟨6, 246, 4, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04254. -/
noncomputable def v04254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys246
    EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid 45 ⟨6, 246, 4, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04255. -/
noncomputable def v04255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 0 ⟨6, 247, 0, 0, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04256. -/
noncomputable def v04256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 1 ⟨6, 247, 0, 0, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04257. -/
noncomputable def v04257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 2 ⟨6, 247, 0, 0, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04258. -/
noncomputable def v04258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 3 ⟨6, 247, 0, 0, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04259. -/
noncomputable def v04259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 4 ⟨6, 247, 0, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04260. -/
noncomputable def v04260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 5 ⟨6, 247, 0, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04261. -/
noncomputable def v04261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 6 ⟨6, 247, 0, 1, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04262. -/
noncomputable def v04262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 7 ⟨6, 247, 0, 1, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04263. -/
noncomputable def v04263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 8 ⟨6, 247, 0, 1, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04264. -/
noncomputable def v04264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 9 ⟨6, 247, 0, 1, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04265. -/
noncomputable def v04265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 10 ⟨6, 247, 0, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04266. -/
noncomputable def v04266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 11 ⟨6, 247, 0, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04267. -/
noncomputable def v04267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 12 ⟨6, 247, 0, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04268. -/
noncomputable def v04268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 13 ⟨6, 247, 0, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04269. -/
noncomputable def v04269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 14 ⟨6, 247, 0, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04270. -/
noncomputable def v04270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 15 ⟨6, 247, 0, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04271. -/
noncomputable def v04271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 16 ⟨6, 247, 0, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04272. -/
noncomputable def v04272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 17 ⟨6, 247, 1, 1, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04273. -/
noncomputable def v04273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 18 ⟨6, 247, 1, 1, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04274. -/
noncomputable def v04274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 19 ⟨6, 247, 1, 1, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04275. -/
noncomputable def v04275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 20 ⟨6, 247, 1, 1, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04276. -/
noncomputable def v04276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 21 ⟨6, 247, 1, 1, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04277. -/
noncomputable def v04277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 22 ⟨6, 247, 1, 1, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04278. -/
noncomputable def v04278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 23 ⟨6, 247, 1, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04279. -/
noncomputable def v04279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 24 ⟨6, 247, 1, 2, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04280. -/
noncomputable def v04280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 25 ⟨6, 247, 1, 2, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04281. -/
noncomputable def v04281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 26 ⟨6, 247, 1, 2, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04282. -/
noncomputable def v04282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 27 ⟨6, 247, 1, 2, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04283. -/
noncomputable def v04283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 28 ⟨6, 247, 1, 2, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04284. -/
noncomputable def v04284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 29 ⟨6, 247, 1, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04285. -/
noncomputable def v04285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 30 ⟨6, 247, 1, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04286. -/
noncomputable def v04286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 31 ⟨6, 247, 1, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04287. -/
noncomputable def v04287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 32 ⟨6, 247, 1, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04288. -/
noncomputable def v04288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 33 ⟨6, 247, 1, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04289. -/
noncomputable def v04289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 34 ⟨6, 247, 1, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04290. -/
noncomputable def v04290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 35 ⟨6, 247, 1, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04291. -/
noncomputable def v04291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 36 ⟨6, 247, 1, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04292. -/
noncomputable def v04292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 37 ⟨6, 247, 1, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04293. -/
noncomputable def v04293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 38 ⟨6, 247, 1, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04294. -/
noncomputable def v04294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 39 ⟨6, 247, 1, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04295. -/
noncomputable def v04295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 40 ⟨6, 247, 1, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04296. -/
noncomputable def v04296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 41 ⟨6, 247, 1, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04297. -/
noncomputable def v04297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 42 ⟨6, 247, 1, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04298. -/
noncomputable def v04298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 43 ⟨6, 247, 1, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04299. -/
noncomputable def v04299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 44 ⟨6, 247, 1, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04300. -/
noncomputable def v04300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 45 ⟨6, 247, 1, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04301. -/
noncomputable def v04301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 46 ⟨6, 247, 1, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04302. -/
noncomputable def v04302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 47 ⟨6, 247, 1, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04303. -/
noncomputable def v04303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 48 ⟨6, 247, 1, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04304. -/
noncomputable def v04304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 49 ⟨6, 247, 1, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04305. -/
noncomputable def v04305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 50 ⟨6, 247, 1, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04306. -/
noncomputable def v04306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 51 ⟨6, 247, 1, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04307. -/
noncomputable def v04307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 52 ⟨6, 247, 1, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04308. -/
noncomputable def v04308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 53 ⟨6, 247, 4, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04309. -/
noncomputable def v04309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 54 ⟨6, 247, 4, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04310. -/
noncomputable def v04310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 55 ⟨6, 247, 4, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04311. -/
noncomputable def v04311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 56 ⟨6, 247, 4, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04312. -/
noncomputable def v04312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 57 ⟨6, 247, 4, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04313. -/
noncomputable def v04313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 58 ⟨6, 247, 4, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04314. -/
noncomputable def v04314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 59 ⟨6, 247, 4, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04315. -/
noncomputable def v04315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 60 ⟨6, 247, 4, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04316. -/
noncomputable def v04316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 61 ⟨6, 247, 4, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04317. -/
noncomputable def v04317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys247
    EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid 62 ⟨6, 247, 4, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04318. -/
noncomputable def v04318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 0 ⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04319. -/
noncomputable def v04319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 1 ⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04320. -/
noncomputable def v04320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 2 ⟨6, 254, 1, 1, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04321. -/
noncomputable def v04321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 3 ⟨6, 254, 1, 1, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04322. -/
noncomputable def v04322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 4 ⟨6, 254, 1, 1, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04323. -/
noncomputable def v04323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 5 ⟨6, 254, 1, 1, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04324. -/
noncomputable def v04324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 6 ⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04325. -/
noncomputable def v04325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 7 ⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04326. -/
noncomputable def v04326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 8 ⟨6, 254, 1, 2, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04327. -/
noncomputable def v04327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 9 ⟨6, 254, 1, 2, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04328. -/
noncomputable def v04328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 10 ⟨6, 254, 1, 2, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04329. -/
noncomputable def v04329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 11 ⟨6, 254, 1, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04330. -/
noncomputable def v04330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 12 ⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04331. -/
noncomputable def v04331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 13 ⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04332. -/
noncomputable def v04332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 14 ⟨6, 254, 1, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04333. -/
noncomputable def v04333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 15 ⟨6, 254, 1, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04334. -/
noncomputable def v04334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 16 ⟨6, 254, 1, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04335. -/
noncomputable def v04335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 17 ⟨6, 254, 1, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04336. -/
noncomputable def v04336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 18 ⟨6, 254, 1, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04337. -/
noncomputable def v04337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 19 ⟨6, 254, 1, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04338. -/
noncomputable def v04338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 20 ⟨6, 254, 1, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04339. -/
noncomputable def v04339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 21 ⟨6, 254, 1, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04340. -/
noncomputable def v04340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 22 ⟨6, 254, 1, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04341. -/
noncomputable def v04341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 23 ⟨6, 254, 1, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04342. -/
noncomputable def v04342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 24 ⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04343. -/
noncomputable def v04343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 25 ⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04344. -/
noncomputable def v04344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 26 ⟨6, 254, 1, 6, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04345. -/
noncomputable def v04345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 27 ⟨6, 254, 1, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04346. -/
noncomputable def v04346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 28 ⟨6, 254, 1, 6, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04347. -/
noncomputable def v04347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 29 ⟨6, 254, 1, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04348. -/
noncomputable def v04348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 30 ⟨6, 254, 1, 6, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04349. -/
noncomputable def v04349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 31 ⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04350. -/
noncomputable def v04350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 32 ⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04351. -/
noncomputable def v04351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 33 ⟨6, 254, 4, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04352. -/
noncomputable def v04352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 34 ⟨6, 254, 4, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04353. -/
noncomputable def v04353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 35 ⟨6, 254, 4, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04354. -/
noncomputable def v04354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 36 ⟨6, 254, 4, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04355. -/
noncomputable def v04355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 37 ⟨6, 254, 4, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04356. -/
noncomputable def v04356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 38 ⟨6, 254, 4, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04357. -/
noncomputable def v04357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 39 ⟨6, 254, 4, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04358. -/
noncomputable def v04358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 40 ⟨6, 254, 4, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04359. -/
noncomputable def v04359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 41 ⟨6, 254, 4, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04360. -/
noncomputable def v04360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 42 ⟨6, 254, 5, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04361. -/
noncomputable def v04361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 43 ⟨6, 254, 5, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04362. -/
noncomputable def v04362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 44 ⟨6, 254, 5, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04363. -/
noncomputable def v04363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 45 ⟨6, 254, 5, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04364. -/
noncomputable def v04364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 46 ⟨6, 254, 5, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04365. -/
noncomputable def v04365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 47 ⟨6, 254, 5, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04366. -/
noncomputable def v04366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 48 ⟨6, 254, 5, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04367. -/
noncomputable def v04367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 49 ⟨6, 254, 5, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04368. -/
noncomputable def v04368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 50 ⟨6, 254, 5, 6, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04369. -/
noncomputable def v04369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 51 ⟨6, 254, 5, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04370. -/
noncomputable def v04370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 52 ⟨6, 254, 5, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04371. -/
noncomputable def v04371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys254
    EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid 53 ⟨6, 254, 5, 6, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04372. -/
noncomputable def v04372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 0 ⟨6, 255, 0, 0, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04373. -/
noncomputable def v04373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 1 ⟨6, 255, 0, 0, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04374. -/
noncomputable def v04374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 2 ⟨6, 255, 0, 0, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04375. -/
noncomputable def v04375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 3 ⟨6, 255, 0, 0, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04376. -/
noncomputable def v04376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 4 ⟨6, 255, 0, 0, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04377. -/
noncomputable def v04377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 5 ⟨6, 255, 0, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04378. -/
noncomputable def v04378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 6 ⟨6, 255, 0, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04379. -/
noncomputable def v04379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 7 ⟨6, 255, 0, 1, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04380. -/
noncomputable def v04380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 8 ⟨6, 255, 0, 1, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04381. -/
noncomputable def v04381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 9 ⟨6, 255, 0, 1, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04382. -/
noncomputable def v04382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 10 ⟨6, 255, 0, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04383. -/
noncomputable def v04383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 11 ⟨6, 255, 0, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04384. -/
noncomputable def v04384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 12 ⟨6, 255, 0, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04385. -/
noncomputable def v04385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 13 ⟨6, 255, 0, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04386. -/
noncomputable def v04386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 14 ⟨6, 255, 0, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04387. -/
noncomputable def v04387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 15 ⟨6, 255, 0, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04388. -/
noncomputable def v04388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 16 ⟨6, 255, 0, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04389. -/
noncomputable def v04389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 17 ⟨6, 255, 0, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04390. -/
noncomputable def v04390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 18 ⟨6, 255, 0, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04391. -/
noncomputable def v04391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 19 ⟨6, 255, 0, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04392. -/
noncomputable def v04392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 20 ⟨6, 255, 0, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04393. -/
noncomputable def v04393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 21 ⟨6, 255, 0, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04394. -/
noncomputable def v04394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 22 ⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04395. -/
noncomputable def v04395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 23 ⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04396. -/
noncomputable def v04396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 24 ⟨6, 255, 1, 1, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04397. -/
noncomputable def v04397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 25 ⟨6, 255, 1, 1, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04398. -/
noncomputable def v04398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 26 ⟨6, 255, 1, 1, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04399. -/
noncomputable def v04399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 27 ⟨6, 255, 1, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04400. -/
noncomputable def v04400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 28 ⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04401. -/
noncomputable def v04401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 29 ⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04402. -/
noncomputable def v04402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 30 ⟨6, 255, 1, 2, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04403. -/
noncomputable def v04403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 31 ⟨6, 255, 1, 2, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04404. -/
noncomputable def v04404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 32 ⟨6, 255, 1, 2, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04405. -/
noncomputable def v04405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 33 ⟨6, 255, 1, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04406. -/
noncomputable def v04406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 34 ⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04407. -/
noncomputable def v04407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 35 ⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04408. -/
noncomputable def v04408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 36 ⟨6, 255, 1, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04409. -/
noncomputable def v04409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 37 ⟨6, 255, 1, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04410. -/
noncomputable def v04410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 38 ⟨6, 255, 1, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04411. -/
noncomputable def v04411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 39 ⟨6, 255, 1, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04412. -/
noncomputable def v04412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 40 ⟨6, 255, 1, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04413. -/
noncomputable def v04413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 41 ⟨6, 255, 1, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04414. -/
noncomputable def v04414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 42 ⟨6, 255, 1, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04415. -/
noncomputable def v04415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 43 ⟨6, 255, 1, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04416. -/
noncomputable def v04416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 44 ⟨6, 255, 1, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04417. -/
noncomputable def v04417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 45 ⟨6, 255, 1, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04418. -/
noncomputable def v04418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 46 ⟨6, 255, 1, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04419. -/
noncomputable def v04419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 47 ⟨6, 255, 1, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04420. -/
noncomputable def v04420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 48 ⟨6, 255, 1, 6, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04421. -/
noncomputable def v04421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 49 ⟨6, 255, 1, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04422. -/
noncomputable def v04422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 50 ⟨6, 255, 1, 6, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04423. -/
noncomputable def v04423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 51 ⟨6, 255, 1, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04424. -/
noncomputable def v04424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 52 ⟨6, 255, 1, 6, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04425. -/
noncomputable def v04425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 53 ⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04426. -/
noncomputable def v04426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 54 ⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04427. -/
noncomputable def v04427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 55 ⟨6, 255, 4, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04428. -/
noncomputable def v04428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 56 ⟨6, 255, 4, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04429. -/
noncomputable def v04429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 57 ⟨6, 255, 4, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04430. -/
noncomputable def v04430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 58 ⟨6, 255, 4, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04431. -/
noncomputable def v04431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 59 ⟨6, 255, 4, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04432. -/
noncomputable def v04432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 60 ⟨6, 255, 4, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04433. -/
noncomputable def v04433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 61 ⟨6, 255, 4, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04434. -/
noncomputable def v04434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 62 ⟨6, 255, 4, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04435. -/
noncomputable def v04435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 63 ⟨6, 255, 4, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04436. -/
noncomputable def v04436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 64 ⟨6, 255, 5, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04437. -/
noncomputable def v04437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 65 ⟨6, 255, 5, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04438. -/
noncomputable def v04438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 66 ⟨6, 255, 5, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04439. -/
noncomputable def v04439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 67 ⟨6, 255, 5, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04440. -/
noncomputable def v04440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 68 ⟨6, 255, 5, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04441. -/
noncomputable def v04441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 69 ⟨6, 255, 5, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04442. -/
noncomputable def v04442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 70 ⟨6, 255, 5, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04443. -/
noncomputable def v04443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 71 ⟨6, 255, 5, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04444. -/
noncomputable def v04444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 72 ⟨6, 255, 5, 6, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04445. -/
noncomputable def v04445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 73 ⟨6, 255, 5, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04446. -/
noncomputable def v04446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 74 ⟨6, 255, 5, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04447. -/
noncomputable def v04447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys255
    EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid 75 ⟨6, 255, 5, 6, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04448. -/
noncomputable def v04448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys510
    EN.Certificate.ReplayCatalogueKeys.Size6.keys510_valid 0 ⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04449. -/
noncomputable def v04449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys510
    EN.Certificate.ReplayCatalogueKeys.Size6.keys510_valid 1 ⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04450. -/
noncomputable def v04450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys510
    EN.Certificate.ReplayCatalogueKeys.Size6.keys510_valid 2 ⟨6, 510, 1, 1, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04451. -/
noncomputable def v04451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys510
    EN.Certificate.ReplayCatalogueKeys.Size6.keys510_valid 3 ⟨6, 510, 1, 1, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04452. -/
noncomputable def v04452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys510
    EN.Certificate.ReplayCatalogueKeys.Size6.keys510_valid 4 ⟨6, 510, 1, 1, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04453. -/
noncomputable def v04453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys510
    EN.Certificate.ReplayCatalogueKeys.Size6.keys510_valid 5 ⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04454. -/
noncomputable def v04454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys510
    EN.Certificate.ReplayCatalogueKeys.Size6.keys510_valid 6 ⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04455. -/
noncomputable def v04455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys510
    EN.Certificate.ReplayCatalogueKeys.Size6.keys510_valid 7 ⟨6, 510, 1, 2, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04456. -/
noncomputable def v04456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys510
    EN.Certificate.ReplayCatalogueKeys.Size6.keys510_valid 8 ⟨6, 510, 1, 2, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04457. -/
noncomputable def v04457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys510
    EN.Certificate.ReplayCatalogueKeys.Size6.keys510_valid 9 ⟨6, 510, 1, 2, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04458. -/
noncomputable def v04458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys510
    EN.Certificate.ReplayCatalogueKeys.Size6.keys510_valid 10 ⟨6, 510, 1, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04459. -/
noncomputable def v04459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys510
    EN.Certificate.ReplayCatalogueKeys.Size6.keys510_valid 11 ⟨6, 510, 1, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04460. -/
noncomputable def v04460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys510
    EN.Certificate.ReplayCatalogueKeys.Size6.keys510_valid 12 ⟨6, 510, 1, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04461. -/
noncomputable def v04461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys510
    EN.Certificate.ReplayCatalogueKeys.Size6.keys510_valid 13 ⟨6, 510, 1, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04462. -/
noncomputable def v04462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys510
    EN.Certificate.ReplayCatalogueKeys.Size6.keys510_valid 14 ⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04463. -/
noncomputable def v04463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys510
    EN.Certificate.ReplayCatalogueKeys.Size6.keys510_valid 15 ⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04464. -/
noncomputable def v04464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys510
    EN.Certificate.ReplayCatalogueKeys.Size6.keys510_valid 16 ⟨6, 510, 1, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04465. -/
noncomputable def v04465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys510
    EN.Certificate.ReplayCatalogueKeys.Size6.keys510_valid 17 ⟨6, 510, 1, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
end EN.Certificate.SharedKeys
