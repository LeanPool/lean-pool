/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The verified pattern and serialization equality for canonical key entry 03759. -/
noncomputable def v03759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid 0 ⟨5, 1023, 0, 0, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03760. -/
noncomputable def v03760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid 1 ⟨5, 1023, 0, 0, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03761. -/
noncomputable def v03761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid 2 ⟨5, 1023, 0, 0, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03762. -/
noncomputable def v03762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid 3 ⟨5, 1023, 0, 0, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03763. -/
noncomputable def v03763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid 4 ⟨5, 1023, 0, 0, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03764. -/
noncomputable def v03764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid 5 ⟨5, 1023, 0, 0, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03765. -/
noncomputable def v03765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid 6 ⟨5, 1023, 0, 0, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03766. -/
noncomputable def v03766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid 7 ⟨5, 1023, 0, 0, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03767. -/
noncomputable def v03767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid 8 ⟨5, 1023, 0, 1, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03768. -/
noncomputable def v03768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid 9 ⟨5, 1023, 0, 1, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03769. -/
noncomputable def v03769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid 10 ⟨5, 1023, 0, 1, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03770. -/
noncomputable def v03770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid 11 ⟨5, 1023, 0, 1, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03771. -/
noncomputable def v03771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid 12 ⟨5, 1023, 0, 1, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03772. -/
noncomputable def v03772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid 13 ⟨5, 1023, 0, 1, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03773. -/
noncomputable def v03773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid 14 ⟨5, 1023, 0, 1, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03774. -/
noncomputable def v03774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid 15 ⟨5, 1023, 0, 1, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03775. -/
noncomputable def v03775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid 16 ⟨5, 1023, 0, 1, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03776. -/
noncomputable def v03776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid 17 ⟨5, 1023, 0, 1, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03777. -/
noncomputable def v03777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid 18 ⟨5, 1023, 0, 1, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03778. -/
noncomputable def v03778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid 19 ⟨5, 1023, 0, 1, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03779. -/
noncomputable def v03779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid 20 ⟨5, 1023, 0, 7, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03780. -/
noncomputable def v03780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid 21 ⟨5, 1023, 0, 7, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03781. -/
noncomputable def v03781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid 22 ⟨5, 1023, 0, 7, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03782. -/
noncomputable def v03782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid 23 ⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03783. -/
noncomputable def v03783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid 24 ⟨5, 1023, 0, 7, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03784. -/
noncomputable def v03784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid 25 ⟨5, 1023, 0, 7, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03785. -/
noncomputable def v03785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid 26 ⟨5, 1023, 0, 7, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03786. -/
noncomputable def v03786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid 27 ⟨5, 1023, 0, 7, #[0, 1, 0, 1, 0]⟩
    rfl
end EN.Certificate.SharedKeys
