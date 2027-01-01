/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The verified pattern and serialization equality for canonical key entry 00726. -/
noncomputable def v00726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys15
    EN.Certificate.ReplayCatalogueKeys.Size5.keys15_valid 0 ⟨5, 15, 0, 0, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00727. -/
noncomputable def v00727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys15
    EN.Certificate.ReplayCatalogueKeys.Size5.keys15_valid 1 ⟨5, 15, 0, 0, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00728. -/
noncomputable def v00728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys15
    EN.Certificate.ReplayCatalogueKeys.Size5.keys15_valid 2 ⟨5, 15, 0, 0, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00729. -/
noncomputable def v00729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys15
    EN.Certificate.ReplayCatalogueKeys.Size5.keys15_valid 3 ⟨5, 15, 0, 0, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00730. -/
noncomputable def v00730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys15
    EN.Certificate.ReplayCatalogueKeys.Size5.keys15_valid 4 ⟨5, 15, 0, 0, #[0, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00731. -/
noncomputable def v00731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys15
    EN.Certificate.ReplayCatalogueKeys.Size5.keys15_valid 5 ⟨5, 15, 0, 0, #[0, 1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00732. -/
noncomputable def v00732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys15
    EN.Certificate.ReplayCatalogueKeys.Size5.keys15_valid 6 ⟨5, 15, 0, 0, #[0, 2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00733. -/
noncomputable def v00733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys15
    EN.Certificate.ReplayCatalogueKeys.Size5.keys15_valid 7 ⟨5, 15, 0, 0, #[1, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00734. -/
noncomputable def v00734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys15
    EN.Certificate.ReplayCatalogueKeys.Size5.keys15_valid 8 ⟨5, 15, 0, 0, #[1, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00735. -/
noncomputable def v00735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys15
    EN.Certificate.ReplayCatalogueKeys.Size5.keys15_valid 9 ⟨5, 15, 0, 0, #[1, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00736. -/
noncomputable def v00736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys15
    EN.Certificate.ReplayCatalogueKeys.Size5.keys15_valid 10 ⟨5, 15, 0, 0, #[2, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00737. -/
noncomputable def v00737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys15
    EN.Certificate.ReplayCatalogueKeys.Size5.keys15_valid 11 ⟨5, 15, 0, 1, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00738. -/
noncomputable def v00738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys15
    EN.Certificate.ReplayCatalogueKeys.Size5.keys15_valid 12 ⟨5, 15, 0, 1, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00739. -/
noncomputable def v00739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys15
    EN.Certificate.ReplayCatalogueKeys.Size5.keys15_valid 13 ⟨5, 15, 0, 1, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00740. -/
noncomputable def v00740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys15
    EN.Certificate.ReplayCatalogueKeys.Size5.keys15_valid 14 ⟨5, 15, 0, 1, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00741. -/
noncomputable def v00741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys15
    EN.Certificate.ReplayCatalogueKeys.Size5.keys15_valid 15 ⟨5, 15, 0, 1, #[0, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00742. -/
noncomputable def v00742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys15
    EN.Certificate.ReplayCatalogueKeys.Size5.keys15_valid 16 ⟨5, 15, 0, 1, #[0, 0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00743. -/
noncomputable def v00743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys15
    EN.Certificate.ReplayCatalogueKeys.Size5.keys15_valid 17 ⟨5, 15, 0, 1, #[0, 0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00744. -/
noncomputable def v00744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys15
    EN.Certificate.ReplayCatalogueKeys.Size5.keys15_valid 18 ⟨5, 15, 0, 1, #[0, 1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00745. -/
noncomputable def v00745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys15
    EN.Certificate.ReplayCatalogueKeys.Size5.keys15_valid 19 ⟨5, 15, 0, 1, #[1, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00746. -/
noncomputable def v00746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys15
    EN.Certificate.ReplayCatalogueKeys.Size5.keys15_valid 20 ⟨5, 15, 0, 1, #[1, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00747. -/
noncomputable def v00747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys15
    EN.Certificate.ReplayCatalogueKeys.Size5.keys15_valid 21 ⟨5, 15, 0, 1, #[1, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00748. -/
noncomputable def v00748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys15
    EN.Certificate.ReplayCatalogueKeys.Size5.keys15_valid 22 ⟨5, 15, 0, 1, #[2, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00749. -/
noncomputable def v00749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 0 ⟨5, 29, 0, 0, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00750. -/
noncomputable def v00750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 1 ⟨5, 29, 0, 0, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00751. -/
noncomputable def v00751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 2 ⟨5, 29, 0, 0, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00752. -/
noncomputable def v00752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 3 ⟨5, 29, 0, 0, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00753. -/
noncomputable def v00753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 4 ⟨5, 29, 0, 0, #[0, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00754. -/
noncomputable def v00754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 5 ⟨5, 29, 0, 0, #[0, 0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00755. -/
noncomputable def v00755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 6 ⟨5, 29, 0, 0, #[0, 0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00756. -/
noncomputable def v00756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 7 ⟨5, 29, 0, 0, #[0, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00757. -/
noncomputable def v00757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 8 ⟨5, 29, 0, 0, #[0, 1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00758. -/
noncomputable def v00758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 9 ⟨5, 29, 0, 0, #[0, 1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00759. -/
noncomputable def v00759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 10 ⟨5, 29, 0, 0, #[0, 2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00760. -/
noncomputable def v00760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 11 ⟨5, 29, 0, 0, #[1, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00761. -/
noncomputable def v00761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 12 ⟨5, 29, 0, 0, #[1, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00762. -/
noncomputable def v00762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 13 ⟨5, 29, 0, 0, #[1, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00763. -/
noncomputable def v00763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 14 ⟨5, 29, 0, 0, #[1, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00764. -/
noncomputable def v00764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 15 ⟨5, 29, 0, 0, #[2, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00765. -/
noncomputable def v00765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 16 ⟨5, 29, 0, 2, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00766. -/
noncomputable def v00766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 17 ⟨5, 29, 0, 2, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00767. -/
noncomputable def v00767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 18 ⟨5, 29, 0, 2, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00768. -/
noncomputable def v00768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 19 ⟨5, 29, 0, 2, #[0, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00769. -/
noncomputable def v00769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 20 ⟨5, 29, 0, 2, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00770. -/
noncomputable def v00770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 21 ⟨5, 29, 0, 2, #[0, 0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00771. -/
noncomputable def v00771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 22 ⟨5, 29, 0, 2, #[0, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00772. -/
noncomputable def v00772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 23 ⟨5, 29, 0, 2, #[0, 0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00773. -/
noncomputable def v00773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 24 ⟨5, 29, 0, 2, #[0, 0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00774. -/
noncomputable def v00774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 25 ⟨5, 29, 0, 2, #[0, 0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00775. -/
noncomputable def v00775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 26 ⟨5, 29, 0, 2, #[0, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00776. -/
noncomputable def v00776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 27 ⟨5, 29, 0, 2, #[0, 1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00777. -/
noncomputable def v00777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 28 ⟨5, 29, 0, 2, #[0, 1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00778. -/
noncomputable def v00778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 29 ⟨5, 29, 0, 2, #[0, 1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00779. -/
noncomputable def v00779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 30 ⟨5, 29, 0, 2, #[0, 2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00780. -/
noncomputable def v00780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 31 ⟨5, 29, 0, 2, #[1, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00781. -/
noncomputable def v00781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 32 ⟨5, 29, 0, 2, #[1, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00782. -/
noncomputable def v00782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 33 ⟨5, 29, 0, 2, #[1, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00783. -/
noncomputable def v00783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 34 ⟨5, 29, 0, 2, #[1, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00784. -/
noncomputable def v00784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 35 ⟨5, 29, 0, 2, #[1, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00785. -/
noncomputable def v00785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 36 ⟨5, 29, 0, 2, #[2, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00786. -/
noncomputable def v00786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 37 ⟨5, 29, 0, 4, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00787. -/
noncomputable def v00787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 38 ⟨5, 29, 0, 4, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00788. -/
noncomputable def v00788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 39 ⟨5, 29, 0, 4, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00789. -/
noncomputable def v00789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 40 ⟨5, 29, 0, 4, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00790. -/
noncomputable def v00790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 41 ⟨5, 29, 0, 4, #[0, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00791. -/
noncomputable def v00791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 42 ⟨5, 29, 0, 4, #[0, 0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00792. -/
noncomputable def v00792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 43 ⟨5, 29, 0, 4, #[0, 0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00793. -/
noncomputable def v00793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 44 ⟨5, 29, 0, 4, #[0, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00794. -/
noncomputable def v00794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 45 ⟨5, 29, 0, 4, #[0, 1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00795. -/
noncomputable def v00795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 46 ⟨5, 29, 0, 4, #[0, 1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00796. -/
noncomputable def v00796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 47 ⟨5, 29, 0, 4, #[0, 2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00797. -/
noncomputable def v00797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 48 ⟨5, 29, 0, 4, #[1, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00798. -/
noncomputable def v00798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 49 ⟨5, 29, 0, 4, #[1, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00799. -/
noncomputable def v00799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 50 ⟨5, 29, 0, 4, #[1, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00800. -/
noncomputable def v00800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 51 ⟨5, 29, 0, 4, #[1, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00801. -/
noncomputable def v00801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 52 ⟨5, 29, 0, 4, #[2, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00802. -/
noncomputable def v00802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 53 ⟨5, 29, 2, 2, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00803. -/
noncomputable def v00803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 54 ⟨5, 29, 2, 2, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00804. -/
noncomputable def v00804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 55 ⟨5, 29, 2, 2, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00805. -/
noncomputable def v00805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 56 ⟨5, 29, 2, 2, #[0, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00806. -/
noncomputable def v00806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 57 ⟨5, 29, 2, 2, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00807. -/
noncomputable def v00807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 58 ⟨5, 29, 2, 2, #[0, 0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00808. -/
noncomputable def v00808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 59 ⟨5, 29, 2, 2, #[0, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00809. -/
noncomputable def v00809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 60 ⟨5, 29, 2, 2, #[0, 0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00810. -/
noncomputable def v00810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 61 ⟨5, 29, 2, 2, #[0, 0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00811. -/
noncomputable def v00811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 62 ⟨5, 29, 2, 2, #[0, 0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00812. -/
noncomputable def v00812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 63 ⟨5, 29, 2, 2, #[0, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00813. -/
noncomputable def v00813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 64 ⟨5, 29, 2, 2, #[0, 1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00814. -/
noncomputable def v00814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 65 ⟨5, 29, 2, 2, #[0, 1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00815. -/
noncomputable def v00815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 66 ⟨5, 29, 2, 2, #[0, 1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00816. -/
noncomputable def v00816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 67 ⟨5, 29, 2, 2, #[0, 2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00817. -/
noncomputable def v00817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 68 ⟨5, 29, 2, 2, #[1, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00818. -/
noncomputable def v00818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 69 ⟨5, 29, 2, 2, #[1, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00819. -/
noncomputable def v00819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 70 ⟨5, 29, 2, 2, #[1, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00820. -/
noncomputable def v00820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 71 ⟨5, 29, 2, 2, #[1, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00821. -/
noncomputable def v00821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 72 ⟨5, 29, 2, 2, #[1, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00822. -/
noncomputable def v00822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 73 ⟨5, 29, 2, 2, #[2, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00823. -/
noncomputable def v00823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 74 ⟨5, 29, 2, 3, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00824. -/
noncomputable def v00824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 75 ⟨5, 29, 2, 3, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00825. -/
noncomputable def v00825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 76 ⟨5, 29, 2, 3, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00826. -/
noncomputable def v00826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 77 ⟨5, 29, 2, 3, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00827. -/
noncomputable def v00827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 78 ⟨5, 29, 2, 3, #[0, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00828. -/
noncomputable def v00828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 79 ⟨5, 29, 2, 3, #[0, 0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00829. -/
noncomputable def v00829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 80 ⟨5, 29, 2, 3, #[0, 0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00830. -/
noncomputable def v00830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 81 ⟨5, 29, 2, 3, #[0, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00831. -/
noncomputable def v00831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 82 ⟨5, 29, 2, 3, #[0, 1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00832. -/
noncomputable def v00832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 83 ⟨5, 29, 2, 3, #[0, 1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00833. -/
noncomputable def v00833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 84 ⟨5, 29, 2, 3, #[0, 2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00834. -/
noncomputable def v00834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 85 ⟨5, 29, 2, 3, #[1, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00835. -/
noncomputable def v00835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 86 ⟨5, 29, 2, 3, #[1, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00836. -/
noncomputable def v00836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 87 ⟨5, 29, 2, 3, #[1, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00837. -/
noncomputable def v00837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 88 ⟨5, 29, 2, 3, #[1, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00838. -/
noncomputable def v00838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 89 ⟨5, 29, 2, 3, #[2, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00839. -/
noncomputable def v00839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 90 ⟨5, 29, 2, 4, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00840. -/
noncomputable def v00840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 91 ⟨5, 29, 2, 4, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00841. -/
noncomputable def v00841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 92 ⟨5, 29, 2, 4, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00842. -/
noncomputable def v00842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 93 ⟨5, 29, 2, 4, #[0, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00843. -/
noncomputable def v00843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 94 ⟨5, 29, 2, 4, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00844. -/
noncomputable def v00844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 95 ⟨5, 29, 2, 4, #[0, 0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00845. -/
noncomputable def v00845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 96 ⟨5, 29, 2, 4, #[0, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00846. -/
noncomputable def v00846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 97 ⟨5, 29, 2, 4, #[0, 0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00847. -/
noncomputable def v00847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 98 ⟨5, 29, 2, 4, #[0, 0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00848. -/
noncomputable def v00848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 99 ⟨5, 29, 2, 4, #[0, 0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00849. -/
noncomputable def v00849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 100 ⟨5, 29, 2, 4, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00850. -/
noncomputable def v00850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 101 ⟨5, 29, 2, 4, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00851. -/
noncomputable def v00851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 102 ⟨5, 29, 2, 4, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00852. -/
noncomputable def v00852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 103 ⟨5, 29, 2, 4, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00853. -/
noncomputable def v00853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 104 ⟨5, 29, 2, 4, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00854. -/
noncomputable def v00854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 105 ⟨5, 29, 2, 4, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00855. -/
noncomputable def v00855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 106 ⟨5, 29, 2, 4, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00856. -/
noncomputable def v00856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 107 ⟨5, 29, 2, 4, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00857. -/
noncomputable def v00857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 108 ⟨5, 29, 2, 4, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00858. -/
noncomputable def v00858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 109 ⟨5, 29, 2, 4, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00859. -/
noncomputable def v00859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 110 ⟨5, 29, 2, 4, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00860. -/
noncomputable def v00860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 111 ⟨5, 29, 4, 4, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00861. -/
noncomputable def v00861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 112 ⟨5, 29, 4, 4, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00862. -/
noncomputable def v00862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 113 ⟨5, 29, 4, 4, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00863. -/
noncomputable def v00863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 114 ⟨5, 29, 4, 4, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00864. -/
noncomputable def v00864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 115 ⟨5, 29, 4, 4, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00865. -/
noncomputable def v00865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 116 ⟨5, 29, 4, 4, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00866. -/
noncomputable def v00866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 117 ⟨5, 29, 4, 4, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00867. -/
noncomputable def v00867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 118 ⟨5, 29, 4, 4, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00868. -/
noncomputable def v00868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 119 ⟨5, 29, 4, 4, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00869. -/
noncomputable def v00869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 120 ⟨5, 29, 4, 4, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00870. -/
noncomputable def v00870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 121 ⟨5, 29, 4, 4, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00871. -/
noncomputable def v00871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 122 ⟨5, 29, 4, 4, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00872. -/
noncomputable def v00872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 123 ⟨5, 29, 4, 4, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00873. -/
noncomputable def v00873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 124 ⟨5, 29, 4, 4, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00874. -/
noncomputable def v00874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 125 ⟨5, 29, 4, 4, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00875. -/
noncomputable def v00875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys29
    EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid 126 ⟨5, 29, 4, 4, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00876. -/
noncomputable def v00876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 0 ⟨5, 31, 0, 0, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00877. -/
noncomputable def v00877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 1 ⟨5, 31, 0, 0, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00878. -/
noncomputable def v00878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 2 ⟨5, 31, 0, 0, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00879. -/
noncomputable def v00879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 3 ⟨5, 31, 0, 0, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00880. -/
noncomputable def v00880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 4 ⟨5, 31, 0, 0, #[0, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00881. -/
noncomputable def v00881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 5 ⟨5, 31, 0, 0, #[0, 0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00882. -/
noncomputable def v00882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 6 ⟨5, 31, 0, 0, #[0, 0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00883. -/
noncomputable def v00883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 7 ⟨5, 31, 0, 0, #[0, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00884. -/
noncomputable def v00884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 8 ⟨5, 31, 0, 0, #[0, 1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00885. -/
noncomputable def v00885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 9 ⟨5, 31, 0, 0, #[0, 1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00886. -/
noncomputable def v00886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 10 ⟨5, 31, 0, 0, #[0, 2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00887. -/
noncomputable def v00887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 11 ⟨5, 31, 0, 0, #[1, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00888. -/
noncomputable def v00888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 12 ⟨5, 31, 0, 0, #[1, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00889. -/
noncomputable def v00889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 13 ⟨5, 31, 0, 0, #[1, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00890. -/
noncomputable def v00890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 14 ⟨5, 31, 0, 0, #[1, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00891. -/
noncomputable def v00891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 15 ⟨5, 31, 0, 0, #[2, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00892. -/
noncomputable def v00892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 16 ⟨5, 31, 0, 1, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00893. -/
noncomputable def v00893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 17 ⟨5, 31, 0, 1, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00894. -/
noncomputable def v00894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 18 ⟨5, 31, 0, 1, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00895. -/
noncomputable def v00895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 19 ⟨5, 31, 0, 1, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00896. -/
noncomputable def v00896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 20 ⟨5, 31, 0, 1, #[0, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00897. -/
noncomputable def v00897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 21 ⟨5, 31, 0, 1, #[0, 0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00898. -/
noncomputable def v00898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 22 ⟨5, 31, 0, 1, #[0, 0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00899. -/
noncomputable def v00899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 23 ⟨5, 31, 0, 1, #[0, 1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00900. -/
noncomputable def v00900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 24 ⟨5, 31, 0, 1, #[1, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00901. -/
noncomputable def v00901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 25 ⟨5, 31, 0, 1, #[1, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00902. -/
noncomputable def v00902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 26 ⟨5, 31, 0, 1, #[1, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00903. -/
noncomputable def v00903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 27 ⟨5, 31, 0, 1, #[2, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00904. -/
noncomputable def v00904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 28 ⟨5, 31, 0, 2, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00905. -/
noncomputable def v00905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 29 ⟨5, 31, 0, 2, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00906. -/
noncomputable def v00906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 30 ⟨5, 31, 0, 2, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00907. -/
noncomputable def v00907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 31 ⟨5, 31, 0, 2, #[0, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00908. -/
noncomputable def v00908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 32 ⟨5, 31, 0, 2, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00909. -/
noncomputable def v00909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 33 ⟨5, 31, 0, 2, #[0, 0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00910. -/
noncomputable def v00910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 34 ⟨5, 31, 0, 2, #[0, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00911. -/
noncomputable def v00911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 35 ⟨5, 31, 0, 2, #[0, 0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00912. -/
noncomputable def v00912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 36 ⟨5, 31, 0, 2, #[0, 0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00913. -/
noncomputable def v00913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 37 ⟨5, 31, 0, 2, #[0, 0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00914. -/
noncomputable def v00914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 38 ⟨5, 31, 0, 2, #[0, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00915. -/
noncomputable def v00915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 39 ⟨5, 31, 0, 2, #[0, 1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00916. -/
noncomputable def v00916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 40 ⟨5, 31, 0, 2, #[0, 1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00917. -/
noncomputable def v00917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 41 ⟨5, 31, 0, 2, #[0, 1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00918. -/
noncomputable def v00918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 42 ⟨5, 31, 0, 2, #[0, 2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00919. -/
noncomputable def v00919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 43 ⟨5, 31, 0, 2, #[1, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00920. -/
noncomputable def v00920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 44 ⟨5, 31, 0, 2, #[1, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00921. -/
noncomputable def v00921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 45 ⟨5, 31, 0, 2, #[1, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00922. -/
noncomputable def v00922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 46 ⟨5, 31, 0, 2, #[1, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00923. -/
noncomputable def v00923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 47 ⟨5, 31, 0, 2, #[1, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00924. -/
noncomputable def v00924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 48 ⟨5, 31, 0, 2, #[2, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00925. -/
noncomputable def v00925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 49 ⟨5, 31, 0, 4, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00926. -/
noncomputable def v00926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 50 ⟨5, 31, 0, 4, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00927. -/
noncomputable def v00927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 51 ⟨5, 31, 0, 4, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00928. -/
noncomputable def v00928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 52 ⟨5, 31, 0, 4, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00929. -/
noncomputable def v00929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 53 ⟨5, 31, 0, 4, #[0, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00930. -/
noncomputable def v00930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 54 ⟨5, 31, 0, 4, #[0, 0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00931. -/
noncomputable def v00931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 55 ⟨5, 31, 0, 4, #[0, 0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00932. -/
noncomputable def v00932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 56 ⟨5, 31, 0, 4, #[0, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00933. -/
noncomputable def v00933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 57 ⟨5, 31, 0, 4, #[0, 1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00934. -/
noncomputable def v00934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 58 ⟨5, 31, 0, 4, #[0, 1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00935. -/
noncomputable def v00935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 59 ⟨5, 31, 0, 4, #[0, 2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00936. -/
noncomputable def v00936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 60 ⟨5, 31, 0, 4, #[1, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00937. -/
noncomputable def v00937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 61 ⟨5, 31, 0, 4, #[1, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00938. -/
noncomputable def v00938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 62 ⟨5, 31, 0, 4, #[1, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00939. -/
noncomputable def v00939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 63 ⟨5, 31, 0, 4, #[1, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00940. -/
noncomputable def v00940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 64 ⟨5, 31, 0, 4, #[2, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00941. -/
noncomputable def v00941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 65 ⟨5, 31, 2, 2, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00942. -/
noncomputable def v00942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 66 ⟨5, 31, 2, 2, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00943. -/
noncomputable def v00943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 67 ⟨5, 31, 2, 2, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00944. -/
noncomputable def v00944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 68 ⟨5, 31, 2, 2, #[0, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00945. -/
noncomputable def v00945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 69 ⟨5, 31, 2, 2, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00946. -/
noncomputable def v00946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 70 ⟨5, 31, 2, 2, #[0, 0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00947. -/
noncomputable def v00947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 71 ⟨5, 31, 2, 2, #[0, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00948. -/
noncomputable def v00948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 72 ⟨5, 31, 2, 2, #[0, 0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00949. -/
noncomputable def v00949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 73 ⟨5, 31, 2, 2, #[0, 0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00950. -/
noncomputable def v00950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 74 ⟨5, 31, 2, 2, #[0, 0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00951. -/
noncomputable def v00951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 75 ⟨5, 31, 2, 2, #[0, 1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00952. -/
noncomputable def v00952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 76 ⟨5, 31, 2, 2, #[1, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00953. -/
noncomputable def v00953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 77 ⟨5, 31, 2, 2, #[1, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00954. -/
noncomputable def v00954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 78 ⟨5, 31, 2, 2, #[1, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00955. -/
noncomputable def v00955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 79 ⟨5, 31, 2, 2, #[1, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00956. -/
noncomputable def v00956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 80 ⟨5, 31, 2, 2, #[2, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00957. -/
noncomputable def v00957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 81 ⟨5, 31, 2, 3, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00958. -/
noncomputable def v00958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 82 ⟨5, 31, 2, 3, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00959. -/
noncomputable def v00959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 83 ⟨5, 31, 2, 3, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00960. -/
noncomputable def v00960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 84 ⟨5, 31, 2, 3, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00961. -/
noncomputable def v00961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 85 ⟨5, 31, 2, 3, #[0, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00962. -/
noncomputable def v00962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 86 ⟨5, 31, 2, 3, #[0, 0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00963. -/
noncomputable def v00963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 87 ⟨5, 31, 2, 3, #[0, 0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00964. -/
noncomputable def v00964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 88 ⟨5, 31, 2, 3, #[0, 1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00965. -/
noncomputable def v00965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 89 ⟨5, 31, 2, 3, #[1, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00966. -/
noncomputable def v00966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 90 ⟨5, 31, 2, 3, #[1, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00967. -/
noncomputable def v00967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 91 ⟨5, 31, 2, 3, #[1, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00968. -/
noncomputable def v00968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 92 ⟨5, 31, 2, 3, #[2, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00969. -/
noncomputable def v00969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 93 ⟨5, 31, 2, 4, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00970. -/
noncomputable def v00970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 94 ⟨5, 31, 2, 4, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00971. -/
noncomputable def v00971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 95 ⟨5, 31, 2, 4, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00972. -/
noncomputable def v00972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 96 ⟨5, 31, 2, 4, #[0, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00973. -/
noncomputable def v00973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 97 ⟨5, 31, 2, 4, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00974. -/
noncomputable def v00974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 98 ⟨5, 31, 2, 4, #[0, 0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00975. -/
noncomputable def v00975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 99 ⟨5, 31, 2, 4, #[0, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00976. -/
noncomputable def v00976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 100 ⟨5, 31, 2, 4, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00977. -/
noncomputable def v00977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 101 ⟨5, 31, 2, 4, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00978. -/
noncomputable def v00978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 102 ⟨5, 31, 2, 4, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00979. -/
noncomputable def v00979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 103 ⟨5, 31, 2, 4, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00980. -/
noncomputable def v00980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 104 ⟨5, 31, 2, 4, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00981. -/
noncomputable def v00981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 105 ⟨5, 31, 2, 4, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00982. -/
noncomputable def v00982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 106 ⟨5, 31, 2, 4, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00983. -/
noncomputable def v00983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 107 ⟨5, 31, 2, 4, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00984. -/
noncomputable def v00984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 108 ⟨5, 31, 2, 4, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00985. -/
noncomputable def v00985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 109 ⟨5, 31, 4, 4, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00986. -/
noncomputable def v00986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 110 ⟨5, 31, 4, 4, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00987. -/
noncomputable def v00987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 111 ⟨5, 31, 4, 4, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00988. -/
noncomputable def v00988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 112 ⟨5, 31, 4, 4, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00989. -/
noncomputable def v00989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 113 ⟨5, 31, 4, 4, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00990. -/
noncomputable def v00990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 114 ⟨5, 31, 4, 4, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00991. -/
noncomputable def v00991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 115 ⟨5, 31, 4, 4, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00992. -/
noncomputable def v00992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 116 ⟨5, 31, 4, 4, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00993. -/
noncomputable def v00993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 117 ⟨5, 31, 4, 4, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00994. -/
noncomputable def v00994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 118 ⟨5, 31, 4, 4, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00995. -/
noncomputable def v00995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 119 ⟨5, 31, 4, 4, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00996. -/
noncomputable def v00996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys31
    EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid 120 ⟨5, 31, 4, 4, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 00997. -/
noncomputable def v00997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 0 ⟨5, 58, 1, 1, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00998. -/
noncomputable def v00998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 1 ⟨5, 58, 1, 1, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00999. -/
noncomputable def v00999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 2 ⟨5, 58, 1, 1, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01000. -/
noncomputable def v01000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 3 ⟨5, 58, 1, 1, #[0, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01001. -/
noncomputable def v01001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 4 ⟨5, 58, 1, 1, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01002. -/
noncomputable def v01002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 5 ⟨5, 58, 1, 1, #[0, 0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01003. -/
noncomputable def v01003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 6 ⟨5, 58, 1, 1, #[0, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01004. -/
noncomputable def v01004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 7 ⟨5, 58, 1, 1, #[0, 0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01005. -/
noncomputable def v01005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 8 ⟨5, 58, 1, 1, #[0, 0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01006. -/
noncomputable def v01006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 9 ⟨5, 58, 1, 1, #[0, 0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01007. -/
noncomputable def v01007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 10 ⟨5, 58, 1, 1, #[0, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01008. -/
noncomputable def v01008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 11 ⟨5, 58, 1, 1, #[0, 1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01009. -/
noncomputable def v01009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 12 ⟨5, 58, 1, 1, #[0, 1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01010. -/
noncomputable def v01010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 13 ⟨5, 58, 1, 1, #[0, 1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01011. -/
noncomputable def v01011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 14 ⟨5, 58, 1, 1, #[0, 2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01012. -/
noncomputable def v01012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 15 ⟨5, 58, 1, 1, #[1, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01013. -/
noncomputable def v01013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 16 ⟨5, 58, 1, 1, #[1, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01014. -/
noncomputable def v01014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 17 ⟨5, 58, 1, 1, #[1, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01015. -/
noncomputable def v01015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 18 ⟨5, 58, 1, 1, #[1, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01016. -/
noncomputable def v01016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 19 ⟨5, 58, 1, 1, #[1, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01017. -/
noncomputable def v01017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 20 ⟨5, 58, 1, 1, #[2, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01018. -/
noncomputable def v01018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 21 ⟨5, 58, 1, 3, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01019. -/
noncomputable def v01019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 22 ⟨5, 58, 1, 3, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01020. -/
noncomputable def v01020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 23 ⟨5, 58, 1, 3, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01021. -/
noncomputable def v01021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 24 ⟨5, 58, 1, 3, #[0, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01022. -/
noncomputable def v01022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 25 ⟨5, 58, 1, 3, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01023. -/
noncomputable def v01023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 26 ⟨5, 58, 1, 3, #[0, 0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01024. -/
noncomputable def v01024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 27 ⟨5, 58, 1, 3, #[0, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01025. -/
noncomputable def v01025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 28 ⟨5, 58, 1, 3, #[0, 0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01026. -/
noncomputable def v01026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 29 ⟨5, 58, 1, 3, #[0, 0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01027. -/
noncomputable def v01027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 30 ⟨5, 58, 1, 3, #[0, 0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01028. -/
noncomputable def v01028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 31 ⟨5, 58, 1, 3, #[0, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01029. -/
noncomputable def v01029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 32 ⟨5, 58, 1, 3, #[0, 1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01030. -/
noncomputable def v01030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 33 ⟨5, 58, 1, 3, #[0, 1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01031. -/
noncomputable def v01031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 34 ⟨5, 58, 1, 3, #[0, 1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01032. -/
noncomputable def v01032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 35 ⟨5, 58, 1, 3, #[0, 2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01033. -/
noncomputable def v01033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 36 ⟨5, 58, 1, 3, #[1, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01034. -/
noncomputable def v01034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 37 ⟨5, 58, 1, 3, #[1, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01035. -/
noncomputable def v01035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 38 ⟨5, 58, 1, 3, #[1, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01036. -/
noncomputable def v01036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 39 ⟨5, 58, 1, 3, #[1, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01037. -/
noncomputable def v01037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 40 ⟨5, 58, 1, 3, #[1, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01038. -/
noncomputable def v01038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 41 ⟨5, 58, 1, 3, #[2, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01039. -/
noncomputable def v01039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 42 ⟨5, 58, 1, 4, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01040. -/
noncomputable def v01040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 43 ⟨5, 58, 1, 4, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01041. -/
noncomputable def v01041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 44 ⟨5, 58, 1, 4, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01042. -/
noncomputable def v01042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 45 ⟨5, 58, 1, 4, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01043. -/
noncomputable def v01043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 46 ⟨5, 58, 1, 4, #[0, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01044. -/
noncomputable def v01044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 47 ⟨5, 58, 1, 4, #[0, 0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01045. -/
noncomputable def v01045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 48 ⟨5, 58, 1, 4, #[0, 0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01046. -/
noncomputable def v01046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 49 ⟨5, 58, 1, 4, #[0, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01047. -/
noncomputable def v01047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 50 ⟨5, 58, 1, 4, #[0, 1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01048. -/
noncomputable def v01048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 51 ⟨5, 58, 1, 4, #[0, 1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01049. -/
noncomputable def v01049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 52 ⟨5, 58, 1, 4, #[0, 1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01050. -/
noncomputable def v01050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 53 ⟨5, 58, 1, 4, #[0, 2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01051. -/
noncomputable def v01051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 54 ⟨5, 58, 1, 4, #[1, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01052. -/
noncomputable def v01052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 55 ⟨5, 58, 1, 5, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01053. -/
noncomputable def v01053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 56 ⟨5, 58, 1, 5, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01054. -/
noncomputable def v01054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 57 ⟨5, 58, 1, 5, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01055. -/
noncomputable def v01055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 58 ⟨5, 58, 1, 5, #[0, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01056. -/
noncomputable def v01056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 59 ⟨5, 58, 1, 5, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01057. -/
noncomputable def v01057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 60 ⟨5, 58, 1, 5, #[0, 0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01058. -/
noncomputable def v01058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 61 ⟨5, 58, 1, 5, #[0, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01059. -/
noncomputable def v01059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 62 ⟨5, 58, 1, 5, #[0, 0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01060. -/
noncomputable def v01060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 63 ⟨5, 58, 1, 5, #[0, 0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01061. -/
noncomputable def v01061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 64 ⟨5, 58, 1, 5, #[0, 0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01062. -/
noncomputable def v01062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 65 ⟨5, 58, 1, 5, #[0, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01063. -/
noncomputable def v01063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 66 ⟨5, 58, 1, 5, #[0, 1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01064. -/
noncomputable def v01064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 67 ⟨5, 58, 1, 5, #[0, 1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01065. -/
noncomputable def v01065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 68 ⟨5, 58, 1, 5, #[0, 1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01066. -/
noncomputable def v01066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 69 ⟨5, 58, 1, 5, #[0, 2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01067. -/
noncomputable def v01067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 70 ⟨5, 58, 1, 5, #[1, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01068. -/
noncomputable def v01068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 71 ⟨5, 58, 1, 5, #[1, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01069. -/
noncomputable def v01069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 72 ⟨5, 58, 1, 5, #[1, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01070. -/
noncomputable def v01070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 73 ⟨5, 58, 1, 5, #[1, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01071. -/
noncomputable def v01071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 74 ⟨5, 58, 1, 5, #[1, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01072. -/
noncomputable def v01072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 75 ⟨5, 58, 1, 5, #[2, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01073. -/
noncomputable def v01073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 76 ⟨5, 58, 3, 3, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01074. -/
noncomputable def v01074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 77 ⟨5, 58, 3, 3, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01075. -/
noncomputable def v01075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 78 ⟨5, 58, 3, 3, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01076. -/
noncomputable def v01076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 79 ⟨5, 58, 3, 3, #[0, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01077. -/
noncomputable def v01077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 80 ⟨5, 58, 3, 3, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01078. -/
noncomputable def v01078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 81 ⟨5, 58, 3, 3, #[0, 0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01079. -/
noncomputable def v01079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 82 ⟨5, 58, 3, 3, #[0, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01080. -/
noncomputable def v01080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 83 ⟨5, 58, 3, 3, #[0, 0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01081. -/
noncomputable def v01081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 84 ⟨5, 58, 3, 3, #[0, 0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01082. -/
noncomputable def v01082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 85 ⟨5, 58, 3, 3, #[0, 0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01083. -/
noncomputable def v01083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 86 ⟨5, 58, 3, 3, #[0, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01084. -/
noncomputable def v01084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 87 ⟨5, 58, 3, 3, #[0, 1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01085. -/
noncomputable def v01085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 88 ⟨5, 58, 3, 3, #[0, 1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01086. -/
noncomputable def v01086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 89 ⟨5, 58, 3, 3, #[0, 1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01087. -/
noncomputable def v01087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 90 ⟨5, 58, 3, 3, #[0, 2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01088. -/
noncomputable def v01088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 91 ⟨5, 58, 3, 3, #[1, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01089. -/
noncomputable def v01089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 92 ⟨5, 58, 3, 3, #[1, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01090. -/
noncomputable def v01090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 93 ⟨5, 58, 3, 3, #[1, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01091. -/
noncomputable def v01091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 94 ⟨5, 58, 3, 3, #[1, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01092. -/
noncomputable def v01092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 95 ⟨5, 58, 3, 3, #[1, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01093. -/
noncomputable def v01093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 96 ⟨5, 58, 3, 3, #[2, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01094. -/
noncomputable def v01094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 97 ⟨5, 58, 3, 5, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01095. -/
noncomputable def v01095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 98 ⟨5, 58, 3, 5, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01096. -/
noncomputable def v01096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 99 ⟨5, 58, 3, 5, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01097. -/
noncomputable def v01097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 100 ⟨5, 58, 3, 5, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01098. -/
noncomputable def v01098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 101 ⟨5, 58, 3, 5, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01099. -/
noncomputable def v01099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 102 ⟨5, 58, 3, 5, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01100. -/
noncomputable def v01100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 103 ⟨5, 58, 3, 5, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01101. -/
noncomputable def v01101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 104 ⟨5, 58, 3, 5, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01102. -/
noncomputable def v01102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 105 ⟨5, 58, 3, 5, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01103. -/
noncomputable def v01103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 106 ⟨5, 58, 3, 5, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01104. -/
noncomputable def v01104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 107 ⟨5, 58, 3, 5, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01105. -/
noncomputable def v01105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 108 ⟨5, 58, 3, 5, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01106. -/
noncomputable def v01106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys58
    EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid 109 ⟨5, 58, 3, 5, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01107. -/
noncomputable def v01107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 0 ⟨5, 59, 0, 0, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01108. -/
noncomputable def v01108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 1 ⟨5, 59, 0, 0, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01109. -/
noncomputable def v01109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 2 ⟨5, 59, 0, 0, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01110. -/
noncomputable def v01110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 3 ⟨5, 59, 0, 0, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01111. -/
noncomputable def v01111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 4 ⟨5, 59, 0, 0, #[0, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01112. -/
noncomputable def v01112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 5 ⟨5, 59, 0, 0, #[0, 0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01113. -/
noncomputable def v01113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 6 ⟨5, 59, 0, 0, #[0, 0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01114. -/
noncomputable def v01114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 7 ⟨5, 59, 0, 0, #[0, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01115. -/
noncomputable def v01115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 8 ⟨5, 59, 0, 0, #[0, 1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01116. -/
noncomputable def v01116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 9 ⟨5, 59, 0, 0, #[0, 1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01117. -/
noncomputable def v01117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 10 ⟨5, 59, 0, 0, #[0, 1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01118. -/
noncomputable def v01118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 11 ⟨5, 59, 0, 0, #[0, 2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01119. -/
noncomputable def v01119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 12 ⟨5, 59, 0, 0, #[1, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01120. -/
noncomputable def v01120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 13 ⟨5, 59, 0, 1, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01121. -/
noncomputable def v01121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 14 ⟨5, 59, 0, 1, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01122. -/
noncomputable def v01122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 15 ⟨5, 59, 0, 1, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01123. -/
noncomputable def v01123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 16 ⟨5, 59, 0, 1, #[0, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01124. -/
noncomputable def v01124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 17 ⟨5, 59, 0, 1, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01125. -/
noncomputable def v01125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 18 ⟨5, 59, 0, 1, #[0, 0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01126. -/
noncomputable def v01126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 19 ⟨5, 59, 0, 1, #[0, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01127. -/
noncomputable def v01127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 20 ⟨5, 59, 0, 1, #[0, 0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01128. -/
noncomputable def v01128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 21 ⟨5, 59, 0, 1, #[0, 0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01129. -/
noncomputable def v01129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 22 ⟨5, 59, 0, 1, #[0, 0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01130. -/
noncomputable def v01130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 23 ⟨5, 59, 0, 1, #[0, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01131. -/
noncomputable def v01131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 24 ⟨5, 59, 0, 1, #[0, 1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01132. -/
noncomputable def v01132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 25 ⟨5, 59, 0, 1, #[0, 1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01133. -/
noncomputable def v01133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 26 ⟨5, 59, 0, 1, #[0, 1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01134. -/
noncomputable def v01134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 27 ⟨5, 59, 0, 1, #[0, 2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01135. -/
noncomputable def v01135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 28 ⟨5, 59, 0, 1, #[1, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01136. -/
noncomputable def v01136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 29 ⟨5, 59, 0, 1, #[1, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01137. -/
noncomputable def v01137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 30 ⟨5, 59, 0, 1, #[1, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01138. -/
noncomputable def v01138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 31 ⟨5, 59, 0, 1, #[1, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01139. -/
noncomputable def v01139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 32 ⟨5, 59, 0, 1, #[1, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01140. -/
noncomputable def v01140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 33 ⟨5, 59, 0, 1, #[2, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01141. -/
noncomputable def v01141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 34 ⟨5, 59, 0, 3, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01142. -/
noncomputable def v01142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 35 ⟨5, 59, 0, 3, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01143. -/
noncomputable def v01143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 36 ⟨5, 59, 0, 3, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01144. -/
noncomputable def v01144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 37 ⟨5, 59, 0, 3, #[0, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01145. -/
noncomputable def v01145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 38 ⟨5, 59, 0, 3, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01146. -/
noncomputable def v01146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 39 ⟨5, 59, 0, 3, #[0, 0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01147. -/
noncomputable def v01147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 40 ⟨5, 59, 0, 3, #[0, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01148. -/
noncomputable def v01148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 41 ⟨5, 59, 0, 3, #[0, 0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01149. -/
noncomputable def v01149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 42 ⟨5, 59, 0, 3, #[0, 0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01150. -/
noncomputable def v01150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 43 ⟨5, 59, 0, 3, #[0, 0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01151. -/
noncomputable def v01151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 44 ⟨5, 59, 0, 3, #[0, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01152. -/
noncomputable def v01152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 45 ⟨5, 59, 0, 3, #[0, 1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01153. -/
noncomputable def v01153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 46 ⟨5, 59, 0, 3, #[0, 1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01154. -/
noncomputable def v01154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 47 ⟨5, 59, 0, 3, #[0, 1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01155. -/
noncomputable def v01155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 48 ⟨5, 59, 0, 3, #[0, 2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01156. -/
noncomputable def v01156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 49 ⟨5, 59, 0, 3, #[1, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01157. -/
noncomputable def v01157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 50 ⟨5, 59, 0, 3, #[1, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01158. -/
noncomputable def v01158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 51 ⟨5, 59, 0, 3, #[1, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01159. -/
noncomputable def v01159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 52 ⟨5, 59, 0, 3, #[1, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01160. -/
noncomputable def v01160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 53 ⟨5, 59, 0, 3, #[1, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01161. -/
noncomputable def v01161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 54 ⟨5, 59, 0, 3, #[2, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01162. -/
noncomputable def v01162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 55 ⟨5, 59, 1, 1, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01163. -/
noncomputable def v01163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 56 ⟨5, 59, 1, 1, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01164. -/
noncomputable def v01164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 57 ⟨5, 59, 1, 1, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01165. -/
noncomputable def v01165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 58 ⟨5, 59, 1, 1, #[0, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01166. -/
noncomputable def v01166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 59 ⟨5, 59, 1, 1, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01167. -/
noncomputable def v01167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 60 ⟨5, 59, 1, 1, #[0, 0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01168. -/
noncomputable def v01168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 61 ⟨5, 59, 1, 1, #[0, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01169. -/
noncomputable def v01169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 62 ⟨5, 59, 1, 1, #[0, 0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01170. -/
noncomputable def v01170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 63 ⟨5, 59, 1, 1, #[0, 0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01171. -/
noncomputable def v01171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 64 ⟨5, 59, 1, 1, #[0, 0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01172. -/
noncomputable def v01172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 65 ⟨5, 59, 1, 1, #[0, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01173. -/
noncomputable def v01173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 66 ⟨5, 59, 1, 1, #[0, 1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01174. -/
noncomputable def v01174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 67 ⟨5, 59, 1, 1, #[0, 1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01175. -/
noncomputable def v01175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 68 ⟨5, 59, 1, 1, #[0, 1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01176. -/
noncomputable def v01176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 69 ⟨5, 59, 1, 1, #[0, 2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01177. -/
noncomputable def v01177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 70 ⟨5, 59, 1, 1, #[1, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01178. -/
noncomputable def v01178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 71 ⟨5, 59, 1, 1, #[1, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01179. -/
noncomputable def v01179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 72 ⟨5, 59, 1, 1, #[1, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01180. -/
noncomputable def v01180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 73 ⟨5, 59, 1, 1, #[1, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01181. -/
noncomputable def v01181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 74 ⟨5, 59, 1, 1, #[1, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01182. -/
noncomputable def v01182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 75 ⟨5, 59, 1, 1, #[2, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01183. -/
noncomputable def v01183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 76 ⟨5, 59, 1, 3, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01184. -/
noncomputable def v01184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 77 ⟨5, 59, 1, 3, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01185. -/
noncomputable def v01185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 78 ⟨5, 59, 1, 3, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01186. -/
noncomputable def v01186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 79 ⟨5, 59, 1, 3, #[0, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01187. -/
noncomputable def v01187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 80 ⟨5, 59, 1, 3, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01188. -/
noncomputable def v01188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 81 ⟨5, 59, 1, 3, #[0, 0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01189. -/
noncomputable def v01189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 82 ⟨5, 59, 1, 3, #[0, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01190. -/
noncomputable def v01190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 83 ⟨5, 59, 1, 3, #[0, 0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01191. -/
noncomputable def v01191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 84 ⟨5, 59, 1, 3, #[0, 0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01192. -/
noncomputable def v01192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 85 ⟨5, 59, 1, 3, #[0, 0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01193. -/
noncomputable def v01193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 86 ⟨5, 59, 1, 3, #[0, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01194. -/
noncomputable def v01194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 87 ⟨5, 59, 1, 3, #[0, 1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01195. -/
noncomputable def v01195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 88 ⟨5, 59, 1, 3, #[0, 1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01196. -/
noncomputable def v01196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 89 ⟨5, 59, 1, 3, #[0, 1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01197. -/
noncomputable def v01197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 90 ⟨5, 59, 1, 3, #[0, 2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01198. -/
noncomputable def v01198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 91 ⟨5, 59, 1, 3, #[1, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01199. -/
noncomputable def v01199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 92 ⟨5, 59, 1, 3, #[1, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01200. -/
noncomputable def v01200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 93 ⟨5, 59, 1, 3, #[1, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01201. -/
noncomputable def v01201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 94 ⟨5, 59, 1, 3, #[1, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01202. -/
noncomputable def v01202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 95 ⟨5, 59, 1, 3, #[1, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01203. -/
noncomputable def v01203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 96 ⟨5, 59, 1, 3, #[2, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01204. -/
noncomputable def v01204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 97 ⟨5, 59, 1, 4, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01205. -/
noncomputable def v01205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 98 ⟨5, 59, 1, 4, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01206. -/
noncomputable def v01206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 99 ⟨5, 59, 1, 4, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01207. -/
noncomputable def v01207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 100 ⟨5, 59, 1, 4, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01208. -/
noncomputable def v01208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 101 ⟨5, 59, 1, 4, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01209. -/
noncomputable def v01209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 102 ⟨5, 59, 1, 4, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01210. -/
noncomputable def v01210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 103 ⟨5, 59, 1, 4, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01211. -/
noncomputable def v01211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 104 ⟨5, 59, 1, 4, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01212. -/
noncomputable def v01212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 105 ⟨5, 59, 1, 4, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01213. -/
noncomputable def v01213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 106 ⟨5, 59, 1, 4, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01214. -/
noncomputable def v01214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 107 ⟨5, 59, 1, 4, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01215. -/
noncomputable def v01215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 108 ⟨5, 59, 1, 4, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01216. -/
noncomputable def v01216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 109 ⟨5, 59, 1, 4, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01217. -/
noncomputable def v01217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 110 ⟨5, 59, 1, 5, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01218. -/
noncomputable def v01218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 111 ⟨5, 59, 1, 5, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01219. -/
noncomputable def v01219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 112 ⟨5, 59, 1, 5, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01220. -/
noncomputable def v01220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 113 ⟨5, 59, 1, 5, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01221. -/
noncomputable def v01221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 114 ⟨5, 59, 1, 5, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01222. -/
noncomputable def v01222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 115 ⟨5, 59, 1, 5, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01223. -/
noncomputable def v01223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 116 ⟨5, 59, 1, 5, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01224. -/
noncomputable def v01224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 117 ⟨5, 59, 1, 5, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01225. -/
noncomputable def v01225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 118 ⟨5, 59, 1, 5, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01226. -/
noncomputable def v01226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 119 ⟨5, 59, 1, 5, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01227. -/
noncomputable def v01227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 120 ⟨5, 59, 1, 5, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01228. -/
noncomputable def v01228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 121 ⟨5, 59, 1, 5, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01229. -/
noncomputable def v01229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 122 ⟨5, 59, 1, 5, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01230. -/
noncomputable def v01230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 123 ⟨5, 59, 1, 5, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01231. -/
noncomputable def v01231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 124 ⟨5, 59, 1, 5, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01232. -/
noncomputable def v01232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 125 ⟨5, 59, 1, 5, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01233. -/
noncomputable def v01233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 126 ⟨5, 59, 1, 5, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01234. -/
noncomputable def v01234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 127 ⟨5, 59, 1, 5, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01235. -/
noncomputable def v01235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 128 ⟨5, 59, 1, 5, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01236. -/
noncomputable def v01236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 129 ⟨5, 59, 1, 5, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01237. -/
noncomputable def v01237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 130 ⟨5, 59, 1, 5, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01238. -/
noncomputable def v01238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 131 ⟨5, 59, 3, 3, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01239. -/
noncomputable def v01239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 132 ⟨5, 59, 3, 3, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01240. -/
noncomputable def v01240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 133 ⟨5, 59, 3, 3, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01241. -/
noncomputable def v01241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 134 ⟨5, 59, 3, 3, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01242. -/
noncomputable def v01242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 135 ⟨5, 59, 3, 3, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01243. -/
noncomputable def v01243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 136 ⟨5, 59, 3, 3, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01244. -/
noncomputable def v01244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 137 ⟨5, 59, 3, 3, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01245. -/
noncomputable def v01245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 138 ⟨5, 59, 3, 3, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01246. -/
noncomputable def v01246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 139 ⟨5, 59, 3, 3, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01247. -/
noncomputable def v01247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 140 ⟨5, 59, 3, 3, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01248. -/
noncomputable def v01248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 141 ⟨5, 59, 3, 3, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01249. -/
noncomputable def v01249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 142 ⟨5, 59, 3, 3, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01250. -/
noncomputable def v01250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 143 ⟨5, 59, 3, 3, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01251. -/
noncomputable def v01251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 144 ⟨5, 59, 3, 3, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01252. -/
noncomputable def v01252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 145 ⟨5, 59, 3, 3, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01253. -/
noncomputable def v01253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 146 ⟨5, 59, 3, 3, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01254. -/
noncomputable def v01254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 147 ⟨5, 59, 3, 3, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01255. -/
noncomputable def v01255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 148 ⟨5, 59, 3, 3, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01256. -/
noncomputable def v01256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 149 ⟨5, 59, 3, 3, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01257. -/
noncomputable def v01257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 150 ⟨5, 59, 3, 3, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01258. -/
noncomputable def v01258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 151 ⟨5, 59, 3, 3, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01259. -/
noncomputable def v01259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 152 ⟨5, 59, 3, 5, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01260. -/
noncomputable def v01260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 153 ⟨5, 59, 3, 5, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01261. -/
noncomputable def v01261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 154 ⟨5, 59, 3, 5, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01262. -/
noncomputable def v01262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 155 ⟨5, 59, 3, 5, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01263. -/
noncomputable def v01263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 156 ⟨5, 59, 3, 5, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01264. -/
noncomputable def v01264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 157 ⟨5, 59, 3, 5, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01265. -/
noncomputable def v01265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 158 ⟨5, 59, 3, 5, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01266. -/
noncomputable def v01266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 159 ⟨5, 59, 3, 5, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01267. -/
noncomputable def v01267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 160 ⟨5, 59, 3, 5, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01268. -/
noncomputable def v01268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 161 ⟨5, 59, 3, 5, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01269. -/
noncomputable def v01269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 162 ⟨5, 59, 3, 5, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01270. -/
noncomputable def v01270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 163 ⟨5, 59, 3, 5, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01271. -/
noncomputable def v01271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys59
    EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid 164 ⟨5, 59, 3, 5, #[1, 1, 0, 0, 0]⟩
    rfl
end EN.Certificate.SharedKeys
