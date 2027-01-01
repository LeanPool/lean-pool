/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The verified pattern and serialization equality for canonical key entry 05686. -/
noncomputable def v05686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 0 ⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05687. -/
noncomputable def v05687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 1 ⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05688. -/
noncomputable def v05688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 2 ⟨6, 703, 0, 0, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05689. -/
noncomputable def v05689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 3 ⟨6, 703, 0, 0, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05690. -/
noncomputable def v05690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 4 ⟨6, 703, 0, 0, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05691. -/
noncomputable def v05691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 5 ⟨6, 703, 0, 0, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05692. -/
noncomputable def v05692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 6 ⟨6, 703, 0, 0, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05693. -/
noncomputable def v05693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 7 ⟨6, 703, 0, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05694. -/
noncomputable def v05694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 8 ⟨6, 703, 0, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05695. -/
noncomputable def v05695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 9 ⟨6, 703, 0, 1, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05696. -/
noncomputable def v05696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 10 ⟨6, 703, 0, 1, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05697. -/
noncomputable def v05697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 11 ⟨6, 703, 0, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05698. -/
noncomputable def v05698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 12 ⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05699. -/
noncomputable def v05699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 13 ⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05700. -/
noncomputable def v05700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 14 ⟨6, 703, 0, 2, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05701. -/
noncomputable def v05701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 15 ⟨6, 703, 0, 2, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05702. -/
noncomputable def v05702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 16 ⟨6, 703, 0, 2, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05703. -/
noncomputable def v05703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 17 ⟨6, 703, 0, 2, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05704. -/
noncomputable def v05704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 18 ⟨6, 703, 0, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05705. -/
noncomputable def v05705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 19 ⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05706. -/
noncomputable def v05706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 20 ⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05707. -/
noncomputable def v05707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 21 ⟨6, 703, 0, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05708. -/
noncomputable def v05708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 22 ⟨6, 703, 0, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05709. -/
noncomputable def v05709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 23 ⟨6, 703, 0, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05710. -/
noncomputable def v05710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 24 ⟨6, 703, 0, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05711. -/
noncomputable def v05711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 25 ⟨6, 703, 0, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05712. -/
noncomputable def v05712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 26 ⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05713. -/
noncomputable def v05713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 27 ⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05714. -/
noncomputable def v05714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 28 ⟨6, 703, 0, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05715. -/
noncomputable def v05715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 29 ⟨6, 703, 0, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05716. -/
noncomputable def v05716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 30 ⟨6, 703, 0, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05717. -/
noncomputable def v05717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 31 ⟨6, 703, 0, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05718. -/
noncomputable def v05718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 32 ⟨6, 703, 0, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05719. -/
noncomputable def v05719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 33 ⟨6, 703, 0, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05720. -/
noncomputable def v05720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 34 ⟨6, 703, 0, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05721. -/
noncomputable def v05721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 35 ⟨6, 703, 0, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05722. -/
noncomputable def v05722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 36 ⟨6, 703, 0, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05723. -/
noncomputable def v05723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 37 ⟨6, 703, 0, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05724. -/
noncomputable def v05724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 38 ⟨6, 703, 0, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05725. -/
noncomputable def v05725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 39 ⟨6, 703, 0, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05726. -/
noncomputable def v05726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 40 ⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05727. -/
noncomputable def v05727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 41 ⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05728. -/
noncomputable def v05728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 42 ⟨6, 703, 0, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05729. -/
noncomputable def v05729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 43 ⟨6, 703, 0, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05730. -/
noncomputable def v05730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 44 ⟨6, 703, 0, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05731. -/
noncomputable def v05731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 45 ⟨6, 703, 0, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05732. -/
noncomputable def v05732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 46 ⟨6, 703, 0, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05733. -/
noncomputable def v05733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 47 ⟨6, 703, 0, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05734. -/
noncomputable def v05734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 48 ⟨6, 703, 0, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05735. -/
noncomputable def v05735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 49 ⟨6, 703, 0, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05736. -/
noncomputable def v05736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 50 ⟨6, 703, 0, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05737. -/
noncomputable def v05737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 51 ⟨6, 703, 0, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05738. -/
noncomputable def v05738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 52 ⟨6, 703, 0, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05739. -/
noncomputable def v05739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 53 ⟨6, 703, 0, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05740. -/
noncomputable def v05740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 54 ⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05741. -/
noncomputable def v05741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 55 ⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05742. -/
noncomputable def v05742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 56 ⟨6, 703, 2, 2, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05743. -/
noncomputable def v05743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 57 ⟨6, 703, 2, 2, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05744. -/
noncomputable def v05744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 58 ⟨6, 703, 2, 2, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05745. -/
noncomputable def v05745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 59 ⟨6, 703, 2, 2, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05746. -/
noncomputable def v05746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 60 ⟨6, 703, 2, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05747. -/
noncomputable def v05747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 61 ⟨6, 703, 2, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05748. -/
noncomputable def v05748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 62 ⟨6, 703, 2, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05749. -/
noncomputable def v05749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 63 ⟨6, 703, 2, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05750. -/
noncomputable def v05750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 64 ⟨6, 703, 2, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05751. -/
noncomputable def v05751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 65 ⟨6, 703, 2, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05752. -/
noncomputable def v05752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 66 ⟨6, 703, 2, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05753. -/
noncomputable def v05753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 67 ⟨6, 703, 2, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05754. -/
noncomputable def v05754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 68 ⟨6, 703, 2, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05755. -/
noncomputable def v05755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 69 ⟨6, 703, 2, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05756. -/
noncomputable def v05756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 70 ⟨6, 703, 2, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05757. -/
noncomputable def v05757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 71 ⟨6, 703, 2, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05758. -/
noncomputable def v05758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 72 ⟨6, 703, 2, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05759. -/
noncomputable def v05759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 73 ⟨6, 703, 2, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05760. -/
noncomputable def v05760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 74 ⟨6, 703, 2, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05761. -/
noncomputable def v05761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 75 ⟨6, 703, 2, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05762. -/
noncomputable def v05762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 76 ⟨6, 703, 2, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05763. -/
noncomputable def v05763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 77 ⟨6, 703, 2, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05764. -/
noncomputable def v05764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 78 ⟨6, 703, 2, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05765. -/
noncomputable def v05765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 79 ⟨6, 703, 2, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05766. -/
noncomputable def v05766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 80 ⟨6, 703, 2, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05767. -/
noncomputable def v05767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 81 ⟨6, 703, 2, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05768. -/
noncomputable def v05768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 82 ⟨6, 703, 2, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05769. -/
noncomputable def v05769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 83 ⟨6, 703, 2, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05770. -/
noncomputable def v05770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 84 ⟨6, 703, 2, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05771. -/
noncomputable def v05771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 85 ⟨6, 703, 2, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05772. -/
noncomputable def v05772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 86 ⟨6, 703, 2, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05773. -/
noncomputable def v05773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 87 ⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05774. -/
noncomputable def v05774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 88 ⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05775. -/
noncomputable def v05775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 89 ⟨6, 703, 2, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05776. -/
noncomputable def v05776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 90 ⟨6, 703, 2, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05777. -/
noncomputable def v05777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 91 ⟨6, 703, 2, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05778. -/
noncomputable def v05778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 92 ⟨6, 703, 2, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05779. -/
noncomputable def v05779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 93 ⟨6, 703, 2, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05780. -/
noncomputable def v05780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 94 ⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05781. -/
noncomputable def v05781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 95 ⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05782. -/
noncomputable def v05782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 96 ⟨6, 703, 4, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05783. -/
noncomputable def v05783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 97 ⟨6, 703, 4, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05784. -/
noncomputable def v05784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 98 ⟨6, 703, 4, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05785. -/
noncomputable def v05785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 99 ⟨6, 703, 4, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05786. -/
noncomputable def v05786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 100 ⟨6, 703, 4, 5, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05787. -/
noncomputable def v05787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 101 ⟨6, 703, 4, 5, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05788. -/
noncomputable def v05788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 102 ⟨6, 703, 4, 5, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05789. -/
noncomputable def v05789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 103 ⟨6, 703, 4, 5, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05790. -/
noncomputable def v05790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 104 ⟨6, 703, 4, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05791. -/
noncomputable def v05791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 105 ⟨6, 703, 4, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05792. -/
noncomputable def v05792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 106 ⟨6, 703, 4, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05793. -/
noncomputable def v05793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 107 ⟨6, 703, 4, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05794. -/
noncomputable def v05794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 108 ⟨6, 703, 4, 7, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05795. -/
noncomputable def v05795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 109 ⟨6, 703, 4, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05796. -/
noncomputable def v05796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 110 ⟨6, 703, 4, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05797. -/
noncomputable def v05797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 111 ⟨6, 703, 5, 5, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05798. -/
noncomputable def v05798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 112 ⟨6, 703, 5, 5, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05799. -/
noncomputable def v05799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 113 ⟨6, 703, 5, 5, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05800. -/
noncomputable def v05800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 114 ⟨6, 703, 5, 5, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05801. -/
noncomputable def v05801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 115 ⟨6, 703, 5, 5, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05802. -/
noncomputable def v05802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 116 ⟨6, 703, 5, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05803. -/
noncomputable def v05803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 117 ⟨6, 703, 5, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05804. -/
noncomputable def v05804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 118 ⟨6, 703, 5, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05805. -/
noncomputable def v05805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 119 ⟨6, 703, 5, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05806. -/
noncomputable def v05806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 120 ⟨6, 703, 5, 7, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05807. -/
noncomputable def v05807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 121 ⟨6, 703, 5, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05808. -/
noncomputable def v05808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 122 ⟨6, 703, 5, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05809. -/
noncomputable def v05809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 123 ⟨6, 703, 7, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05810. -/
noncomputable def v05810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 124 ⟨6, 703, 7, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05811. -/
noncomputable def v05811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 125 ⟨6, 703, 7, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05812. -/
noncomputable def v05812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 126 ⟨6, 703, 7, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05813. -/
noncomputable def v05813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 127 ⟨6, 703, 7, 7, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05814. -/
noncomputable def v05814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 128 ⟨6, 703, 7, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05815. -/
noncomputable def v05815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 129 ⟨6, 703, 7, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05816. -/
noncomputable def v05816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 130 ⟨6, 703, 7, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05817. -/
noncomputable def v05817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 131 ⟨6, 703, 7, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05818. -/
noncomputable def v05818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 132 ⟨6, 703, 7, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05819. -/
noncomputable def v05819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 133 ⟨6, 703, 7, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05820. -/
noncomputable def v05820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys703
    EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid 134 ⟨6, 703, 7, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05821. -/
noncomputable def v05821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 0 ⟨6, 758, 1, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05822. -/
noncomputable def v05822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 1 ⟨6, 758, 1, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05823. -/
noncomputable def v05823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 2 ⟨6, 758, 1, 1, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05824. -/
noncomputable def v05824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 3 ⟨6, 758, 1, 1, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05825. -/
noncomputable def v05825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 4 ⟨6, 758, 1, 1, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05826. -/
noncomputable def v05826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 5 ⟨6, 758, 1, 1, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05827. -/
noncomputable def v05827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 6 ⟨6, 758, 1, 1, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05828. -/
noncomputable def v05828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 7 ⟨6, 758, 1, 2, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05829. -/
noncomputable def v05829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 8 ⟨6, 758, 1, 2, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05830. -/
noncomputable def v05830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 9 ⟨6, 758, 1, 2, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05831. -/
noncomputable def v05831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 10 ⟨6, 758, 1, 2, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05832. -/
noncomputable def v05832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 11 ⟨6, 758, 1, 2, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05833. -/
noncomputable def v05833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 12 ⟨6, 758, 1, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05834. -/
noncomputable def v05834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 13 ⟨6, 758, 1, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05835. -/
noncomputable def v05835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 14 ⟨6, 758, 1, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05836. -/
noncomputable def v05836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 15 ⟨6, 758, 1, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05837. -/
noncomputable def v05837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 16 ⟨6, 758, 1, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05838. -/
noncomputable def v05838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 17 ⟨6, 758, 1, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05839. -/
noncomputable def v05839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 18 ⟨6, 758, 1, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05840. -/
noncomputable def v05840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 19 ⟨6, 758, 1, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05841. -/
noncomputable def v05841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 20 ⟨6, 758, 1, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05842. -/
noncomputable def v05842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 21 ⟨6, 758, 1, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05843. -/
noncomputable def v05843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 22 ⟨6, 758, 1, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05844. -/
noncomputable def v05844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 23 ⟨6, 758, 1, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05845. -/
noncomputable def v05845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 24 ⟨6, 758, 1, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05846. -/
noncomputable def v05846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 25 ⟨6, 758, 1, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05847. -/
noncomputable def v05847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 26 ⟨6, 758, 1, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05848. -/
noncomputable def v05848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 27 ⟨6, 758, 1, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05849. -/
noncomputable def v05849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 28 ⟨6, 758, 1, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05850. -/
noncomputable def v05850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 29 ⟨6, 758, 1, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05851. -/
noncomputable def v05851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 30 ⟨6, 758, 1, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05852. -/
noncomputable def v05852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 31 ⟨6, 758, 1, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05853. -/
noncomputable def v05853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 32 ⟨6, 758, 1, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05854. -/
noncomputable def v05854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 33 ⟨6, 758, 1, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05855. -/
noncomputable def v05855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 34 ⟨6, 758, 1, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05856. -/
noncomputable def v05856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 35 ⟨6, 758, 1, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05857. -/
noncomputable def v05857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 36 ⟨6, 758, 1, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05858. -/
noncomputable def v05858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 37 ⟨6, 758, 1, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05859. -/
noncomputable def v05859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 38 ⟨6, 758, 1, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05860. -/
noncomputable def v05860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 39 ⟨6, 758, 1, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05861. -/
noncomputable def v05861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 40 ⟨6, 758, 1, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05862. -/
noncomputable def v05862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 41 ⟨6, 758, 1, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05863. -/
noncomputable def v05863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 42 ⟨6, 758, 1, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05864. -/
noncomputable def v05864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 43 ⟨6, 758, 4, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05865. -/
noncomputable def v05865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 44 ⟨6, 758, 4, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05866. -/
noncomputable def v05866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 45 ⟨6, 758, 4, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05867. -/
noncomputable def v05867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 46 ⟨6, 758, 4, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05868. -/
noncomputable def v05868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 47 ⟨6, 758, 4, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05869. -/
noncomputable def v05869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 48 ⟨6, 758, 4, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05870. -/
noncomputable def v05870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 49 ⟨6, 758, 4, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05871. -/
noncomputable def v05871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 50 ⟨6, 758, 4, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05872. -/
noncomputable def v05872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 51 ⟨6, 758, 4, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05873. -/
noncomputable def v05873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 52 ⟨6, 758, 4, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05874. -/
noncomputable def v05874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 53 ⟨6, 758, 4, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05875. -/
noncomputable def v05875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 54 ⟨6, 758, 4, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05876. -/
noncomputable def v05876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 55 ⟨6, 758, 4, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05877. -/
noncomputable def v05877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 56 ⟨6, 758, 4, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05878. -/
noncomputable def v05878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 57 ⟨6, 758, 4, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05879. -/
noncomputable def v05879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 58 ⟨6, 758, 4, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05880. -/
noncomputable def v05880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 59 ⟨6, 758, 9, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05881. -/
noncomputable def v05881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 60 ⟨6, 758, 9, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05882. -/
noncomputable def v05882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 61 ⟨6, 758, 9, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05883. -/
noncomputable def v05883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys758
    EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid 62 ⟨6, 758, 9, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05884. -/
noncomputable def v05884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 0 ⟨6, 759, 0, 0, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05885. -/
noncomputable def v05885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 1 ⟨6, 759, 0, 0, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05886. -/
noncomputable def v05886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 2 ⟨6, 759, 0, 0, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05887. -/
noncomputable def v05887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 3 ⟨6, 759, 0, 0, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05888. -/
noncomputable def v05888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 4 ⟨6, 759, 0, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05889. -/
noncomputable def v05889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 5 ⟨6, 759, 0, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05890. -/
noncomputable def v05890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 6 ⟨6, 759, 0, 1, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05891. -/
noncomputable def v05891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 7 ⟨6, 759, 0, 1, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05892. -/
noncomputable def v05892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 8 ⟨6, 759, 0, 1, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05893. -/
noncomputable def v05893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 9 ⟨6, 759, 0, 1, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05894. -/
noncomputable def v05894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 10 ⟨6, 759, 0, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05895. -/
noncomputable def v05895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 11 ⟨6, 759, 0, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05896. -/
noncomputable def v05896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 12 ⟨6, 759, 0, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05897. -/
noncomputable def v05897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 13 ⟨6, 759, 0, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05898. -/
noncomputable def v05898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 14 ⟨6, 759, 0, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05899. -/
noncomputable def v05899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 15 ⟨6, 759, 0, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05900. -/
noncomputable def v05900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 16 ⟨6, 759, 0, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05901. -/
noncomputable def v05901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 17 ⟨6, 759, 0, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05902. -/
noncomputable def v05902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 18 ⟨6, 759, 0, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05903. -/
noncomputable def v05903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 19 ⟨6, 759, 0, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05904. -/
noncomputable def v05904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 20 ⟨6, 759, 0, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05905. -/
noncomputable def v05905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 21 ⟨6, 759, 1, 1, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05906. -/
noncomputable def v05906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 22 ⟨6, 759, 1, 1, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05907. -/
noncomputable def v05907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 23 ⟨6, 759, 1, 1, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05908. -/
noncomputable def v05908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 24 ⟨6, 759, 1, 1, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05909. -/
noncomputable def v05909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 25 ⟨6, 759, 1, 1, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05910. -/
noncomputable def v05910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 26 ⟨6, 759, 1, 1, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05911. -/
noncomputable def v05911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 27 ⟨6, 759, 1, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05912. -/
noncomputable def v05912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 28 ⟨6, 759, 1, 2, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05913. -/
noncomputable def v05913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 29 ⟨6, 759, 1, 2, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05914. -/
noncomputable def v05914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 30 ⟨6, 759, 1, 2, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05915. -/
noncomputable def v05915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 31 ⟨6, 759, 1, 2, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05916. -/
noncomputable def v05916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 32 ⟨6, 759, 1, 2, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05917. -/
noncomputable def v05917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 33 ⟨6, 759, 1, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05918. -/
noncomputable def v05918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 34 ⟨6, 759, 1, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05919. -/
noncomputable def v05919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 35 ⟨6, 759, 1, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05920. -/
noncomputable def v05920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 36 ⟨6, 759, 1, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05921. -/
noncomputable def v05921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 37 ⟨6, 759, 1, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05922. -/
noncomputable def v05922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 38 ⟨6, 759, 1, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05923. -/
noncomputable def v05923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 39 ⟨6, 759, 1, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05924. -/
noncomputable def v05924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 40 ⟨6, 759, 1, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05925. -/
noncomputable def v05925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 41 ⟨6, 759, 1, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05926. -/
noncomputable def v05926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 42 ⟨6, 759, 1, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05927. -/
noncomputable def v05927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 43 ⟨6, 759, 1, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05928. -/
noncomputable def v05928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 44 ⟨6, 759, 1, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05929. -/
noncomputable def v05929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 45 ⟨6, 759, 1, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05930. -/
noncomputable def v05930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 46 ⟨6, 759, 1, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05931. -/
noncomputable def v05931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 47 ⟨6, 759, 1, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05932. -/
noncomputable def v05932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 48 ⟨6, 759, 1, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05933. -/
noncomputable def v05933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 49 ⟨6, 759, 1, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05934. -/
noncomputable def v05934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 50 ⟨6, 759, 1, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05935. -/
noncomputable def v05935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 51 ⟨6, 759, 1, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05936. -/
noncomputable def v05936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 52 ⟨6, 759, 1, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05937. -/
noncomputable def v05937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 53 ⟨6, 759, 1, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05938. -/
noncomputable def v05938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 54 ⟨6, 759, 1, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05939. -/
noncomputable def v05939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 55 ⟨6, 759, 1, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05940. -/
noncomputable def v05940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 56 ⟨6, 759, 1, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05941. -/
noncomputable def v05941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 57 ⟨6, 759, 1, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05942. -/
noncomputable def v05942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 58 ⟨6, 759, 1, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05943. -/
noncomputable def v05943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 59 ⟨6, 759, 1, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05944. -/
noncomputable def v05944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 60 ⟨6, 759, 1, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05945. -/
noncomputable def v05945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 61 ⟨6, 759, 1, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05946. -/
noncomputable def v05946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 62 ⟨6, 759, 1, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05947. -/
noncomputable def v05947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 63 ⟨6, 759, 1, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05948. -/
noncomputable def v05948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 64 ⟨6, 759, 4, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05949. -/
noncomputable def v05949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 65 ⟨6, 759, 4, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05950. -/
noncomputable def v05950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 66 ⟨6, 759, 4, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05951. -/
noncomputable def v05951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 67 ⟨6, 759, 4, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05952. -/
noncomputable def v05952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 68 ⟨6, 759, 4, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05953. -/
noncomputable def v05953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 69 ⟨6, 759, 4, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05954. -/
noncomputable def v05954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 70 ⟨6, 759, 4, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05955. -/
noncomputable def v05955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 71 ⟨6, 759, 4, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05956. -/
noncomputable def v05956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 72 ⟨6, 759, 4, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05957. -/
noncomputable def v05957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 73 ⟨6, 759, 4, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05958. -/
noncomputable def v05958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 74 ⟨6, 759, 4, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05959. -/
noncomputable def v05959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 75 ⟨6, 759, 4, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05960. -/
noncomputable def v05960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 76 ⟨6, 759, 4, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05961. -/
noncomputable def v05961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 77 ⟨6, 759, 4, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05962. -/
noncomputable def v05962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 78 ⟨6, 759, 4, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05963. -/
noncomputable def v05963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 79 ⟨6, 759, 4, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05964. -/
noncomputable def v05964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 80 ⟨6, 759, 9, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05965. -/
noncomputable def v05965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 81 ⟨6, 759, 9, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05966. -/
noncomputable def v05966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 82 ⟨6, 759, 9, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05967. -/
noncomputable def v05967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid 83 ⟨6, 759, 9, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05968. -/
noncomputable def v05968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 0 ⟨6, 760, 3, 3, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05969. -/
noncomputable def v05969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 1 ⟨6, 760, 3, 3, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05970. -/
noncomputable def v05970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 2 ⟨6, 760, 3, 3, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05971. -/
noncomputable def v05971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 3 ⟨6, 760, 3, 3, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05972. -/
noncomputable def v05972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 4 ⟨6, 760, 3, 3, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05973. -/
noncomputable def v05973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 5 ⟨6, 760, 3, 3, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05974. -/
noncomputable def v05974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 6 ⟨6, 760, 3, 4, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05975. -/
noncomputable def v05975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 7 ⟨6, 760, 3, 4, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05976. -/
noncomputable def v05976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 8 ⟨6, 760, 3, 4, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05977. -/
noncomputable def v05977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 9 ⟨6, 760, 3, 4, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05978. -/
noncomputable def v05978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 10 ⟨6, 760, 3, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05979. -/
noncomputable def v05979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 11 ⟨6, 760, 3, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05980. -/
noncomputable def v05980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 12 ⟨6, 760, 3, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05981. -/
noncomputable def v05981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 13 ⟨6, 760, 3, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05982. -/
noncomputable def v05982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 14 ⟨6, 760, 3, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05983. -/
noncomputable def v05983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 15 ⟨6, 760, 3, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05984. -/
noncomputable def v05984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 16 ⟨6, 760, 3, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05985. -/
noncomputable def v05985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 17 ⟨6, 760, 3, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05986. -/
noncomputable def v05986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 18 ⟨6, 760, 3, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05987. -/
noncomputable def v05987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 19 ⟨6, 760, 3, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05988. -/
noncomputable def v05988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 20 ⟨6, 760, 3, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05989. -/
noncomputable def v05989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 21 ⟨6, 760, 3, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05990. -/
noncomputable def v05990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 22 ⟨6, 760, 3, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05991. -/
noncomputable def v05991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 23 ⟨6, 760, 3, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05992. -/
noncomputable def v05992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 24 ⟨6, 760, 3, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05993. -/
noncomputable def v05993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 25 ⟨6, 760, 3, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05994. -/
noncomputable def v05994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 26 ⟨6, 760, 3, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05995. -/
noncomputable def v05995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 27 ⟨6, 760, 3, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05996. -/
noncomputable def v05996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 28 ⟨6, 760, 3, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05997. -/
noncomputable def v05997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 29 ⟨6, 760, 3, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05998. -/
noncomputable def v05998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 30 ⟨6, 760, 3, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05999. -/
noncomputable def v05999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 31 ⟨6, 760, 4, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06000. -/
noncomputable def v06000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 32 ⟨6, 760, 4, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06001. -/
noncomputable def v06001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 33 ⟨6, 760, 4, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06002. -/
noncomputable def v06002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 34 ⟨6, 760, 4, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06003. -/
noncomputable def v06003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 35 ⟨6, 760, 4, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06004. -/
noncomputable def v06004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 36 ⟨6, 760, 4, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06005. -/
noncomputable def v06005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 37 ⟨6, 760, 4, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06006. -/
noncomputable def v06006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 38 ⟨6, 760, 4, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06007. -/
noncomputable def v06007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 39 ⟨6, 760, 4, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06008. -/
noncomputable def v06008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 40 ⟨6, 760, 4, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06009. -/
noncomputable def v06009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 41 ⟨6, 760, 4, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06010. -/
noncomputable def v06010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 42 ⟨6, 760, 4, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06011. -/
noncomputable def v06011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 43 ⟨6, 760, 4, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06012. -/
noncomputable def v06012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 44 ⟨6, 760, 4, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06013. -/
noncomputable def v06013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 45 ⟨6, 760, 4, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06014. -/
noncomputable def v06014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 46 ⟨6, 760, 4, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06015. -/
noncomputable def v06015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 47 ⟨6, 760, 4, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06016. -/
noncomputable def v06016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 48 ⟨6, 760, 4, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06017. -/
noncomputable def v06017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 49 ⟨6, 760, 4, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06018. -/
noncomputable def v06018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 50 ⟨6, 760, 4, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06019. -/
noncomputable def v06019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 51 ⟨6, 760, 4, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06020. -/
noncomputable def v06020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 52 ⟨6, 760, 4, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06021. -/
noncomputable def v06021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 53 ⟨6, 760, 4, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06022. -/
noncomputable def v06022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 54 ⟨6, 760, 4, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06023. -/
noncomputable def v06023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 55 ⟨6, 760, 4, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06024. -/
noncomputable def v06024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 56 ⟨6, 760, 5, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06025. -/
noncomputable def v06025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 57 ⟨6, 760, 5, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06026. -/
noncomputable def v06026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 58 ⟨6, 760, 5, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06027. -/
noncomputable def v06027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 59 ⟨6, 760, 5, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06028. -/
noncomputable def v06028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 60 ⟨6, 760, 5, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06029. -/
noncomputable def v06029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 61 ⟨6, 760, 5, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06030. -/
noncomputable def v06030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 62 ⟨6, 760, 5, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06031. -/
noncomputable def v06031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 63 ⟨6, 760, 5, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06032. -/
noncomputable def v06032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 64 ⟨6, 760, 5, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06033. -/
noncomputable def v06033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 65 ⟨6, 760, 5, 6, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06034. -/
noncomputable def v06034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 66 ⟨6, 760, 5, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06035. -/
noncomputable def v06035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 67 ⟨6, 760, 5, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06036. -/
noncomputable def v06036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 68 ⟨6, 760, 5, 6, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06037. -/
noncomputable def v06037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 69 ⟨6, 760, 5, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06038. -/
noncomputable def v06038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 70 ⟨6, 760, 5, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06039. -/
noncomputable def v06039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 71 ⟨6, 760, 5, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06040. -/
noncomputable def v06040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 72 ⟨6, 760, 5, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06041. -/
noncomputable def v06041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 73 ⟨6, 760, 5, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06042. -/
noncomputable def v06042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 74 ⟨6, 760, 5, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06043. -/
noncomputable def v06043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 75 ⟨6, 760, 5, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06044. -/
noncomputable def v06044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 76 ⟨6, 760, 5, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06045. -/
noncomputable def v06045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 77 ⟨6, 760, 5, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06046. -/
noncomputable def v06046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 78 ⟨6, 760, 5, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06047. -/
noncomputable def v06047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 79 ⟨6, 760, 5, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06048. -/
noncomputable def v06048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 80 ⟨6, 760, 5, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06049. -/
noncomputable def v06049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 81 ⟨6, 760, 5, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06050. -/
noncomputable def v06050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 82 ⟨6, 760, 5, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06051. -/
noncomputable def v06051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 83 ⟨6, 760, 7, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06052. -/
noncomputable def v06052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 84 ⟨6, 760, 7, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06053. -/
noncomputable def v06053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 85 ⟨6, 760, 7, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06054. -/
noncomputable def v06054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 86 ⟨6, 760, 7, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06055. -/
noncomputable def v06055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 87 ⟨6, 760, 7, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06056. -/
noncomputable def v06056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 88 ⟨6, 760, 7, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06057. -/
noncomputable def v06057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 89 ⟨6, 760, 7, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06058. -/
noncomputable def v06058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 90 ⟨6, 760, 7, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06059. -/
noncomputable def v06059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 91 ⟨6, 760, 7, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06060. -/
noncomputable def v06060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 92 ⟨6, 760, 7, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06061. -/
noncomputable def v06061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 93 ⟨6, 760, 7, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06062. -/
noncomputable def v06062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 94 ⟨6, 760, 7, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06063. -/
noncomputable def v06063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 95 ⟨6, 760, 9, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06064. -/
noncomputable def v06064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 96 ⟨6, 760, 9, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06065. -/
noncomputable def v06065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 97 ⟨6, 760, 9, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06066. -/
noncomputable def v06066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 98 ⟨6, 760, 9, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06067. -/
noncomputable def v06067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 99 ⟨6, 760, 9, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06068. -/
noncomputable def v06068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys760
    EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid 100 ⟨6, 760, 9, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06069. -/
noncomputable def v06069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 0 ⟨6, 761, 0, 0, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06070. -/
noncomputable def v06070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 1 ⟨6, 761, 0, 0, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06071. -/
noncomputable def v06071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 2 ⟨6, 761, 0, 0, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06072. -/
noncomputable def v06072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 3 ⟨6, 761, 0, 0, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06073. -/
noncomputable def v06073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 4 ⟨6, 761, 0, 0, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06074. -/
noncomputable def v06074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 5 ⟨6, 761, 0, 0, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06075. -/
noncomputable def v06075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 6 ⟨6, 761, 0, 3, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06076. -/
noncomputable def v06076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 7 ⟨6, 761, 0, 3, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06077. -/
noncomputable def v06077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 8 ⟨6, 761, 0, 3, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06078. -/
noncomputable def v06078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 9 ⟨6, 761, 0, 3, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06079. -/
noncomputable def v06079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 10 ⟨6, 761, 0, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06080. -/
noncomputable def v06080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 11 ⟨6, 761, 0, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06081. -/
noncomputable def v06081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 12 ⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06082. -/
noncomputable def v06082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 13 ⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06083. -/
noncomputable def v06083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 14 ⟨6, 761, 0, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06084. -/
noncomputable def v06084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 15 ⟨6, 761, 0, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06085. -/
noncomputable def v06085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 16 ⟨6, 761, 0, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06086. -/
noncomputable def v06086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 17 ⟨6, 761, 0, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06087. -/
noncomputable def v06087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 18 ⟨6, 761, 0, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06088. -/
noncomputable def v06088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 19 ⟨6, 761, 0, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06089. -/
noncomputable def v06089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 20 ⟨6, 761, 0, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06090. -/
noncomputable def v06090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 21 ⟨6, 761, 0, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06091. -/
noncomputable def v06091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 22 ⟨6, 761, 0, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06092. -/
noncomputable def v06092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 23 ⟨6, 761, 0, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06093. -/
noncomputable def v06093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 24 ⟨6, 761, 0, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06094. -/
noncomputable def v06094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 25 ⟨6, 761, 0, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06095. -/
noncomputable def v06095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 26 ⟨6, 761, 0, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06096. -/
noncomputable def v06096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 27 ⟨6, 761, 0, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06097. -/
noncomputable def v06097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 28 ⟨6, 761, 0, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06098. -/
noncomputable def v06098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 29 ⟨6, 761, 0, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06099. -/
noncomputable def v06099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 30 ⟨6, 761, 0, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06100. -/
noncomputable def v06100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 31 ⟨6, 761, 0, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06101. -/
noncomputable def v06101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 32 ⟨6, 761, 0, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06102. -/
noncomputable def v06102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 33 ⟨6, 761, 0, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06103. -/
noncomputable def v06103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 34 ⟨6, 761, 0, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06104. -/
noncomputable def v06104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 35 ⟨6, 761, 0, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06105. -/
noncomputable def v06105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 36 ⟨6, 761, 0, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06106. -/
noncomputable def v06106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 37 ⟨6, 761, 3, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06107. -/
noncomputable def v06107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 38 ⟨6, 761, 3, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06108. -/
noncomputable def v06108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 39 ⟨6, 761, 3, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06109. -/
noncomputable def v06109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 40 ⟨6, 761, 3, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06110. -/
noncomputable def v06110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 41 ⟨6, 761, 3, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06111. -/
noncomputable def v06111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 42 ⟨6, 761, 3, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06112. -/
noncomputable def v06112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 43 ⟨6, 761, 3, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06113. -/
noncomputable def v06113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 44 ⟨6, 761, 3, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06114. -/
noncomputable def v06114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 45 ⟨6, 761, 3, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06115. -/
noncomputable def v06115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 46 ⟨6, 761, 3, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06116. -/
noncomputable def v06116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 47 ⟨6, 761, 3, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06117. -/
noncomputable def v06117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 48 ⟨6, 761, 3, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06118. -/
noncomputable def v06118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 49 ⟨6, 761, 3, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06119. -/
noncomputable def v06119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 50 ⟨6, 761, 3, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06120. -/
noncomputable def v06120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 51 ⟨6, 761, 3, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06121. -/
noncomputable def v06121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 52 ⟨6, 761, 3, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06122. -/
noncomputable def v06122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 53 ⟨6, 761, 3, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06123. -/
noncomputable def v06123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 54 ⟨6, 761, 3, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06124. -/
noncomputable def v06124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 55 ⟨6, 761, 3, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06125. -/
noncomputable def v06125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 56 ⟨6, 761, 3, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06126. -/
noncomputable def v06126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 57 ⟨6, 761, 3, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06127. -/
noncomputable def v06127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 58 ⟨6, 761, 3, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06128. -/
noncomputable def v06128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 59 ⟨6, 761, 3, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06129. -/
noncomputable def v06129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 60 ⟨6, 761, 3, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06130. -/
noncomputable def v06130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 61 ⟨6, 761, 3, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06131. -/
noncomputable def v06131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 62 ⟨6, 761, 3, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06132. -/
noncomputable def v06132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 63 ⟨6, 761, 3, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06133. -/
noncomputable def v06133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 64 ⟨6, 761, 3, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06134. -/
noncomputable def v06134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 65 ⟨6, 761, 3, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06135. -/
noncomputable def v06135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 66 ⟨6, 761, 3, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06136. -/
noncomputable def v06136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 67 ⟨6, 761, 3, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06137. -/
noncomputable def v06137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 68 ⟨6, 761, 4, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06138. -/
noncomputable def v06138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 69 ⟨6, 761, 4, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06139. -/
noncomputable def v06139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 70 ⟨6, 761, 4, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06140. -/
noncomputable def v06140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 71 ⟨6, 761, 4, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06141. -/
noncomputable def v06141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 72 ⟨6, 761, 4, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06142. -/
noncomputable def v06142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 73 ⟨6, 761, 4, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06143. -/
noncomputable def v06143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 74 ⟨6, 761, 4, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06144. -/
noncomputable def v06144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 75 ⟨6, 761, 4, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06145. -/
noncomputable def v06145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 76 ⟨6, 761, 4, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06146. -/
noncomputable def v06146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 77 ⟨6, 761, 4, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06147. -/
noncomputable def v06147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 78 ⟨6, 761, 4, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06148. -/
noncomputable def v06148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 79 ⟨6, 761, 4, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06149. -/
noncomputable def v06149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 80 ⟨6, 761, 4, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06150. -/
noncomputable def v06150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 81 ⟨6, 761, 4, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06151. -/
noncomputable def v06151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 82 ⟨6, 761, 4, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06152. -/
noncomputable def v06152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 83 ⟨6, 761, 4, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06153. -/
noncomputable def v06153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 84 ⟨6, 761, 4, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06154. -/
noncomputable def v06154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 85 ⟨6, 761, 4, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06155. -/
noncomputable def v06155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 86 ⟨6, 761, 4, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06156. -/
noncomputable def v06156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 87 ⟨6, 761, 4, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06157. -/
noncomputable def v06157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 88 ⟨6, 761, 4, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06158. -/
noncomputable def v06158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 89 ⟨6, 761, 4, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06159. -/
noncomputable def v06159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 90 ⟨6, 761, 4, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06160. -/
noncomputable def v06160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 91 ⟨6, 761, 4, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06161. -/
noncomputable def v06161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 92 ⟨6, 761, 4, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06162. -/
noncomputable def v06162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 93 ⟨6, 761, 5, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06163. -/
noncomputable def v06163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 94 ⟨6, 761, 5, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06164. -/
noncomputable def v06164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 95 ⟨6, 761, 5, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06165. -/
noncomputable def v06165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 96 ⟨6, 761, 5, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06166. -/
noncomputable def v06166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 97 ⟨6, 761, 5, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06167. -/
noncomputable def v06167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 98 ⟨6, 761, 5, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06168. -/
noncomputable def v06168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 99 ⟨6, 761, 5, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06169. -/
noncomputable def v06169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 100 ⟨6, 761, 5, 6, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06170. -/
noncomputable def v06170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 101 ⟨6, 761, 5, 6, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06171. -/
noncomputable def v06171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 102 ⟨6, 761, 5, 6, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06172. -/
noncomputable def v06172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 103 ⟨6, 761, 5, 6, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06173. -/
noncomputable def v06173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 104 ⟨6, 761, 5, 6, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06174. -/
noncomputable def v06174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 105 ⟨6, 761, 5, 6, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06175. -/
noncomputable def v06175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 106 ⟨6, 761, 5, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06176. -/
noncomputable def v06176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 107 ⟨6, 761, 5, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06177. -/
noncomputable def v06177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 108 ⟨6, 761, 5, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06178. -/
noncomputable def v06178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 109 ⟨6, 761, 5, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06179. -/
noncomputable def v06179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 110 ⟨6, 761, 5, 7, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06180. -/
noncomputable def v06180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 111 ⟨6, 761, 5, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06181. -/
noncomputable def v06181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 112 ⟨6, 761, 5, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06182. -/
noncomputable def v06182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 113 ⟨6, 761, 5, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06183. -/
noncomputable def v06183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 114 ⟨6, 761, 5, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06184. -/
noncomputable def v06184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 115 ⟨6, 761, 5, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06185. -/
noncomputable def v06185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 116 ⟨6, 761, 5, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06186. -/
noncomputable def v06186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 117 ⟨6, 761, 5, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06187. -/
noncomputable def v06187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 118 ⟨6, 761, 5, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06188. -/
noncomputable def v06188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 119 ⟨6, 761, 5, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06189. -/
noncomputable def v06189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 120 ⟨6, 761, 7, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06190. -/
noncomputable def v06190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 121 ⟨6, 761, 7, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06191. -/
noncomputable def v06191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 122 ⟨6, 761, 7, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06192. -/
noncomputable def v06192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 123 ⟨6, 761, 7, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06193. -/
noncomputable def v06193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 124 ⟨6, 761, 7, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06194. -/
noncomputable def v06194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 125 ⟨6, 761, 7, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06195. -/
noncomputable def v06195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 126 ⟨6, 761, 7, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06196. -/
noncomputable def v06196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 127 ⟨6, 761, 7, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06197. -/
noncomputable def v06197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 128 ⟨6, 761, 7, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06198. -/
noncomputable def v06198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 129 ⟨6, 761, 7, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06199. -/
noncomputable def v06199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 130 ⟨6, 761, 7, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06200. -/
noncomputable def v06200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 131 ⟨6, 761, 7, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06201. -/
noncomputable def v06201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 132 ⟨6, 761, 9, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06202. -/
noncomputable def v06202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 133 ⟨6, 761, 9, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06203. -/
noncomputable def v06203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 134 ⟨6, 761, 9, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06204. -/
noncomputable def v06204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 135 ⟨6, 761, 9, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06205. -/
noncomputable def v06205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 136 ⟨6, 761, 9, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06206. -/
noncomputable def v06206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys761
    EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid 137 ⟨6, 761, 9, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
end EN.Certificate.SharedKeys
