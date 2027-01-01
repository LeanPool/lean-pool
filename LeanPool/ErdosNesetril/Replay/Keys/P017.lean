/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The verified pattern and serialization equality for canonical key entry 08656. -/
noncomputable def v08656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 0 ⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08657. -/
noncomputable def v08657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 1 ⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08658. -/
noncomputable def v08658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 2 ⟨6, 1781, 0, 0, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08659. -/
noncomputable def v08659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 3 ⟨6, 1781, 0, 0, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08660. -/
noncomputable def v08660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 4 ⟨6, 1781, 0, 0, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08661. -/
noncomputable def v08661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 5 ⟨6, 1781, 0, 0, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08662. -/
noncomputable def v08662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 6 ⟨6, 1781, 0, 0, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08663. -/
noncomputable def v08663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 7 ⟨6, 1781, 0, 2, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08664. -/
noncomputable def v08664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 8 ⟨6, 1781, 0, 2, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08665. -/
noncomputable def v08665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 9 ⟨6, 1781, 0, 2, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08666. -/
noncomputable def v08666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 10 ⟨6, 1781, 0, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08667. -/
noncomputable def v08667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 11 ⟨6, 1781, 0, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08668. -/
noncomputable def v08668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 12 ⟨6, 1781, 0, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08669. -/
noncomputable def v08669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 13 ⟨6, 1781, 0, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08670. -/
noncomputable def v08670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 14 ⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08671. -/
noncomputable def v08671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 15 ⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08672. -/
noncomputable def v08672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 16 ⟨6, 1781, 0, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08673. -/
noncomputable def v08673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 17 ⟨6, 1781, 0, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08674. -/
noncomputable def v08674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 18 ⟨6, 1781, 0, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08675. -/
noncomputable def v08675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 19 ⟨6, 1781, 0, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08676. -/
noncomputable def v08676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 20 ⟨6, 1781, 0, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08677. -/
noncomputable def v08677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 21 ⟨6, 1781, 0, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08678. -/
noncomputable def v08678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 22 ⟨6, 1781, 0, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08679. -/
noncomputable def v08679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 23 ⟨6, 1781, 0, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08680. -/
noncomputable def v08680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 24 ⟨6, 1781, 0, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08681. -/
noncomputable def v08681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 25 ⟨6, 1781, 0, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08682. -/
noncomputable def v08682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 26 ⟨6, 1781, 0, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08683. -/
noncomputable def v08683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 27 ⟨6, 1781, 0, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08684. -/
noncomputable def v08684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 28 ⟨6, 1781, 0, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08685. -/
noncomputable def v08685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 29 ⟨6, 1781, 0, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08686. -/
noncomputable def v08686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 30 ⟨6, 1781, 0, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08687. -/
noncomputable def v08687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 31 ⟨6, 1781, 0, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08688. -/
noncomputable def v08688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 32 ⟨6, 1781, 0, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08689. -/
noncomputable def v08689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 33 ⟨6, 1781, 0, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08690. -/
noncomputable def v08690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 34 ⟨6, 1781, 0, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08691. -/
noncomputable def v08691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 35 ⟨6, 1781, 0, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08692. -/
noncomputable def v08692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 36 ⟨6, 1781, 0, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08693. -/
noncomputable def v08693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 37 ⟨6, 1781, 0, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08694. -/
noncomputable def v08694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 38 ⟨6, 1781, 0, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08695. -/
noncomputable def v08695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 39 ⟨6, 1781, 0, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08696. -/
noncomputable def v08696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 40 ⟨6, 1781, 0, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08697. -/
noncomputable def v08697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 41 ⟨6, 1781, 0, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08698. -/
noncomputable def v08698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 42 ⟨6, 1781, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08699. -/
noncomputable def v08699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 43 ⟨6, 1781, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08700. -/
noncomputable def v08700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 44 ⟨6, 1781, 0, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08701. -/
noncomputable def v08701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 45 ⟨6, 1781, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08702. -/
noncomputable def v08702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 46 ⟨6, 1781, 0, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08703. -/
noncomputable def v08703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 47 ⟨6, 1781, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08704. -/
noncomputable def v08704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 48 ⟨6, 1781, 0, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08705. -/
noncomputable def v08705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 49 ⟨6, 1781, 0, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08706. -/
noncomputable def v08706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 50 ⟨6, 1781, 0, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08707. -/
noncomputable def v08707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 51 ⟨6, 1781, 0, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08708. -/
noncomputable def v08708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 52 ⟨6, 1781, 0, 10, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08709. -/
noncomputable def v08709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 53 ⟨6, 1781, 0, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08710. -/
noncomputable def v08710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 54 ⟨6, 1781, 0, 10, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08711. -/
noncomputable def v08711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 55 ⟨6, 1781, 0, 10, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08712. -/
noncomputable def v08712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 56 ⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08713. -/
noncomputable def v08713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 57 ⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08714. -/
noncomputable def v08714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 58 ⟨6, 1781, 2, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08715. -/
noncomputable def v08715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 59 ⟨6, 1781, 2, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08716. -/
noncomputable def v08716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 60 ⟨6, 1781, 2, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08717. -/
noncomputable def v08717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 61 ⟨6, 1781, 2, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08718. -/
noncomputable def v08718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 62 ⟨6, 1781, 2, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08719. -/
noncomputable def v08719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 63 ⟨6, 1781, 2, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08720. -/
noncomputable def v08720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 64 ⟨6, 1781, 2, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08721. -/
noncomputable def v08721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 65 ⟨6, 1781, 2, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08722. -/
noncomputable def v08722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 66 ⟨6, 1781, 2, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08723. -/
noncomputable def v08723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 67 ⟨6, 1781, 2, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08724. -/
noncomputable def v08724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 68 ⟨6, 1781, 2, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08725. -/
noncomputable def v08725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 69 ⟨6, 1781, 2, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08726. -/
noncomputable def v08726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 70 ⟨6, 1781, 2, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08727. -/
noncomputable def v08727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 71 ⟨6, 1781, 2, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08728. -/
noncomputable def v08728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 72 ⟨6, 1781, 2, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08729. -/
noncomputable def v08729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 73 ⟨6, 1781, 2, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08730. -/
noncomputable def v08730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 74 ⟨6, 1781, 2, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08731. -/
noncomputable def v08731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 75 ⟨6, 1781, 2, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08732. -/
noncomputable def v08732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 76 ⟨6, 1781, 2, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08733. -/
noncomputable def v08733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 77 ⟨6, 1781, 2, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08734. -/
noncomputable def v08734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 78 ⟨6, 1781, 2, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08735. -/
noncomputable def v08735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 79 ⟨6, 1781, 2, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08736. -/
noncomputable def v08736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 80 ⟨6, 1781, 2, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08737. -/
noncomputable def v08737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 81 ⟨6, 1781, 2, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08738. -/
noncomputable def v08738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 82 ⟨6, 1781, 2, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08739. -/
noncomputable def v08739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 83 ⟨6, 1781, 2, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08740. -/
noncomputable def v08740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 84 ⟨6, 1781, 2, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08741. -/
noncomputable def v08741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 85 ⟨6, 1781, 2, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08742. -/
noncomputable def v08742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 86 ⟨6, 1781, 2, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08743. -/
noncomputable def v08743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 87 ⟨6, 1781, 2, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08744. -/
noncomputable def v08744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 88 ⟨6, 1781, 2, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08745. -/
noncomputable def v08745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 89 ⟨6, 1781, 2, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08746. -/
noncomputable def v08746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 90 ⟨6, 1781, 2, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08747. -/
noncomputable def v08747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 91 ⟨6, 1781, 2, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08748. -/
noncomputable def v08748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 92 ⟨6, 1781, 2, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08749. -/
noncomputable def v08749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 93 ⟨6, 1781, 2, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08750. -/
noncomputable def v08750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 94 ⟨6, 1781, 2, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08751. -/
noncomputable def v08751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 95 ⟨6, 1781, 2, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08752. -/
noncomputable def v08752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 96 ⟨6, 1781, 2, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08753. -/
noncomputable def v08753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 97 ⟨6, 1781, 2, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08754. -/
noncomputable def v08754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 98 ⟨6, 1781, 2, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08755. -/
noncomputable def v08755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 99 ⟨6, 1781, 2, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08756. -/
noncomputable def v08756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 100 ⟨6, 1781, 2, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08757. -/
noncomputable def v08757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 101 ⟨6, 1781, 2, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08758. -/
noncomputable def v08758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 102 ⟨6, 1781, 2, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08759. -/
noncomputable def v08759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 103 ⟨6, 1781, 2, 10, #[0, 1, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08760. -/
noncomputable def v08760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 104 ⟨6, 1781, 2, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08761. -/
noncomputable def v08761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 105 ⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08762. -/
noncomputable def v08762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 106 ⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08763. -/
noncomputable def v08763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 107 ⟨6, 1781, 4, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08764. -/
noncomputable def v08764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 108 ⟨6, 1781, 4, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08765. -/
noncomputable def v08765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 109 ⟨6, 1781, 4, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08766. -/
noncomputable def v08766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 110 ⟨6, 1781, 4, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08767. -/
noncomputable def v08767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 111 ⟨6, 1781, 4, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08768. -/
noncomputable def v08768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 112 ⟨6, 1781, 4, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08769. -/
noncomputable def v08769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 113 ⟨6, 1781, 4, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08770. -/
noncomputable def v08770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 114 ⟨6, 1781, 4, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08771. -/
noncomputable def v08771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 115 ⟨6, 1781, 4, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08772. -/
noncomputable def v08772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 116 ⟨6, 1781, 4, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08773. -/
noncomputable def v08773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 117 ⟨6, 1781, 4, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08774. -/
noncomputable def v08774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 118 ⟨6, 1781, 4, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08775. -/
noncomputable def v08775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 119 ⟨6, 1781, 4, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08776. -/
noncomputable def v08776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 120 ⟨6, 1781, 4, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08777. -/
noncomputable def v08777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 121 ⟨6, 1781, 4, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08778. -/
noncomputable def v08778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 122 ⟨6, 1781, 4, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08779. -/
noncomputable def v08779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 123 ⟨6, 1781, 4, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08780. -/
noncomputable def v08780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 124 ⟨6, 1781, 4, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08781. -/
noncomputable def v08781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 125 ⟨6, 1781, 4, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08782. -/
noncomputable def v08782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 126 ⟨6, 1781, 4, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08783. -/
noncomputable def v08783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 127 ⟨6, 1781, 4, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08784. -/
noncomputable def v08784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 128 ⟨6, 1781, 4, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08785. -/
noncomputable def v08785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 129 ⟨6, 1781, 4, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08786. -/
noncomputable def v08786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 130 ⟨6, 1781, 4, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08787. -/
noncomputable def v08787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 131 ⟨6, 1781, 4, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08788. -/
noncomputable def v08788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 132 ⟨6, 1781, 4, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08789. -/
noncomputable def v08789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 133 ⟨6, 1781, 4, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08790. -/
noncomputable def v08790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 134 ⟨6, 1781, 4, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08791. -/
noncomputable def v08791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 135 ⟨6, 1781, 4, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08792. -/
noncomputable def v08792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 136 ⟨6, 1781, 4, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08793. -/
noncomputable def v08793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 137 ⟨6, 1781, 4, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08794. -/
noncomputable def v08794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 138 ⟨6, 1781, 4, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08795. -/
noncomputable def v08795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 139 ⟨6, 1781, 4, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08796. -/
noncomputable def v08796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 140 ⟨6, 1781, 4, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08797. -/
noncomputable def v08797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 141 ⟨6, 1781, 4, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08798. -/
noncomputable def v08798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 142 ⟨6, 1781, 4, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08799. -/
noncomputable def v08799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 143 ⟨6, 1781, 4, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08800. -/
noncomputable def v08800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 144 ⟨6, 1781, 4, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08801. -/
noncomputable def v08801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 145 ⟨6, 1781, 4, 10, #[0, 1, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08802. -/
noncomputable def v08802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 146 ⟨6, 1781, 4, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08803. -/
noncomputable def v08803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 147 ⟨6, 1781, 5, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08804. -/
noncomputable def v08804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 148 ⟨6, 1781, 5, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08805. -/
noncomputable def v08805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 149 ⟨6, 1781, 5, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08806. -/
noncomputable def v08806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 150 ⟨6, 1781, 5, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08807. -/
noncomputable def v08807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 151 ⟨6, 1781, 5, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08808. -/
noncomputable def v08808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 152 ⟨6, 1781, 5, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08809. -/
noncomputable def v08809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 153 ⟨6, 1781, 5, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08810. -/
noncomputable def v08810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 154 ⟨6, 1781, 5, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08811. -/
noncomputable def v08811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 155 ⟨6, 1781, 5, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08812. -/
noncomputable def v08812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 156 ⟨6, 1781, 5, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08813. -/
noncomputable def v08813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 157 ⟨6, 1781, 5, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08814. -/
noncomputable def v08814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 158 ⟨6, 1781, 5, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08815. -/
noncomputable def v08815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 159 ⟨6, 1781, 5, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08816. -/
noncomputable def v08816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 160 ⟨6, 1781, 5, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08817. -/
noncomputable def v08817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 161 ⟨6, 1781, 5, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08818. -/
noncomputable def v08818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 162 ⟨6, 1781, 5, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08819. -/
noncomputable def v08819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 163 ⟨6, 1781, 5, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08820. -/
noncomputable def v08820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 164 ⟨6, 1781, 5, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08821. -/
noncomputable def v08821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 165 ⟨6, 1781, 5, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08822. -/
noncomputable def v08822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 166 ⟨6, 1781, 5, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08823. -/
noncomputable def v08823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 167 ⟨6, 1781, 5, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08824. -/
noncomputable def v08824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 168 ⟨6, 1781, 5, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08825. -/
noncomputable def v08825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 169 ⟨6, 1781, 5, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08826. -/
noncomputable def v08826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 170 ⟨6, 1781, 5, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08827. -/
noncomputable def v08827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 171 ⟨6, 1781, 5, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08828. -/
noncomputable def v08828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 172 ⟨6, 1781, 5, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08829. -/
noncomputable def v08829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 173 ⟨6, 1781, 5, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08830. -/
noncomputable def v08830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 174 ⟨6, 1781, 5, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08831. -/
noncomputable def v08831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 175 ⟨6, 1781, 5, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08832. -/
noncomputable def v08832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 176 ⟨6, 1781, 5, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08833. -/
noncomputable def v08833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 177 ⟨6, 1781, 5, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08834. -/
noncomputable def v08834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 178 ⟨6, 1781, 5, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08835. -/
noncomputable def v08835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 179 ⟨6, 1781, 5, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08836. -/
noncomputable def v08836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 180 ⟨6, 1781, 5, 10, #[0, 1, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08837. -/
noncomputable def v08837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 181 ⟨6, 1781, 5, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08838. -/
noncomputable def v08838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 182 ⟨6, 1781, 6, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08839. -/
noncomputable def v08839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 183 ⟨6, 1781, 6, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08840. -/
noncomputable def v08840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 184 ⟨6, 1781, 6, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08841. -/
noncomputable def v08841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 185 ⟨6, 1781, 6, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08842. -/
noncomputable def v08842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 186 ⟨6, 1781, 6, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08843. -/
noncomputable def v08843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 187 ⟨6, 1781, 6, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08844. -/
noncomputable def v08844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 188 ⟨6, 1781, 6, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08845. -/
noncomputable def v08845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 189 ⟨6, 1781, 6, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08846. -/
noncomputable def v08846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 190 ⟨6, 1781, 6, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08847. -/
noncomputable def v08847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 191 ⟨6, 1781, 6, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08848. -/
noncomputable def v08848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 192 ⟨6, 1781, 6, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08849. -/
noncomputable def v08849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 193 ⟨6, 1781, 6, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08850. -/
noncomputable def v08850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 194 ⟨6, 1781, 6, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08851. -/
noncomputable def v08851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 195 ⟨6, 1781, 6, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08852. -/
noncomputable def v08852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 196 ⟨6, 1781, 6, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08853. -/
noncomputable def v08853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 197 ⟨6, 1781, 6, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08854. -/
noncomputable def v08854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 198 ⟨6, 1781, 6, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08855. -/
noncomputable def v08855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 199 ⟨6, 1781, 6, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08856. -/
noncomputable def v08856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 200 ⟨6, 1781, 6, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08857. -/
noncomputable def v08857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 201 ⟨6, 1781, 6, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08858. -/
noncomputable def v08858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 202 ⟨6, 1781, 6, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08859. -/
noncomputable def v08859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 203 ⟨6, 1781, 6, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08860. -/
noncomputable def v08860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 204 ⟨6, 1781, 6, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08861. -/
noncomputable def v08861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 205 ⟨6, 1781, 6, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08862. -/
noncomputable def v08862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 206 ⟨6, 1781, 6, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08863. -/
noncomputable def v08863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 207 ⟨6, 1781, 6, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08864. -/
noncomputable def v08864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 208 ⟨6, 1781, 6, 10, #[0, 1, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08865. -/
noncomputable def v08865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 209 ⟨6, 1781, 6, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08866. -/
noncomputable def v08866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 210 ⟨6, 1781, 7, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08867. -/
noncomputable def v08867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 211 ⟨6, 1781, 7, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08868. -/
noncomputable def v08868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 212 ⟨6, 1781, 7, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08869. -/
noncomputable def v08869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 213 ⟨6, 1781, 7, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08870. -/
noncomputable def v08870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 214 ⟨6, 1781, 7, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08871. -/
noncomputable def v08871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 215 ⟨6, 1781, 7, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08872. -/
noncomputable def v08872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 216 ⟨6, 1781, 7, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08873. -/
noncomputable def v08873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 217 ⟨6, 1781, 7, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08874. -/
noncomputable def v08874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 218 ⟨6, 1781, 7, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08875. -/
noncomputable def v08875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 219 ⟨6, 1781, 7, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08876. -/
noncomputable def v08876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 220 ⟨6, 1781, 7, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08877. -/
noncomputable def v08877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 221 ⟨6, 1781, 7, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08878. -/
noncomputable def v08878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 222 ⟨6, 1781, 7, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08879. -/
noncomputable def v08879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 223 ⟨6, 1781, 7, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08880. -/
noncomputable def v08880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 224 ⟨6, 1781, 7, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08881. -/
noncomputable def v08881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 225 ⟨6, 1781, 7, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08882. -/
noncomputable def v08882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 226 ⟨6, 1781, 7, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08883. -/
noncomputable def v08883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 227 ⟨6, 1781, 7, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08884. -/
noncomputable def v08884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 228 ⟨6, 1781, 7, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08885. -/
noncomputable def v08885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 229 ⟨6, 1781, 7, 10, #[0, 1, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08886. -/
noncomputable def v08886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 230 ⟨6, 1781, 7, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08887. -/
noncomputable def v08887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 231 ⟨6, 1781, 9, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08888. -/
noncomputable def v08888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 232 ⟨6, 1781, 9, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08889. -/
noncomputable def v08889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 233 ⟨6, 1781, 9, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08890. -/
noncomputable def v08890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 234 ⟨6, 1781, 9, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08891. -/
noncomputable def v08891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 235 ⟨6, 1781, 9, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08892. -/
noncomputable def v08892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 236 ⟨6, 1781, 9, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08893. -/
noncomputable def v08893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 237 ⟨6, 1781, 9, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08894. -/
noncomputable def v08894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 238 ⟨6, 1781, 9, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08895. -/
noncomputable def v08895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 239 ⟨6, 1781, 9, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08896. -/
noncomputable def v08896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 240 ⟨6, 1781, 9, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08897. -/
noncomputable def v08897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 241 ⟨6, 1781, 9, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08898. -/
noncomputable def v08898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 242 ⟨6, 1781, 9, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08899. -/
noncomputable def v08899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 243 ⟨6, 1781, 9, 10, #[0, 1, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08900. -/
noncomputable def v08900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 244 ⟨6, 1781, 9, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08901. -/
noncomputable def v08901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 245 ⟨6, 1781, 10, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08902. -/
noncomputable def v08902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 246 ⟨6, 1781, 10, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08903. -/
noncomputable def v08903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 247 ⟨6, 1781, 10, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08904. -/
noncomputable def v08904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 248 ⟨6, 1781, 10, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08905. -/
noncomputable def v08905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 249 ⟨6, 1781, 10, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08906. -/
noncomputable def v08906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 250 ⟨6, 1781, 10, 10, #[0, 1, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08907. -/
noncomputable def v08907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1781
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid 251 ⟨6, 1781, 10, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08908. -/
noncomputable def v08908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 0 ⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08909. -/
noncomputable def v08909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 1 ⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08910. -/
noncomputable def v08910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 2 ⟨6, 1783, 0, 0, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08911. -/
noncomputable def v08911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 3 ⟨6, 1783, 0, 0, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08912. -/
noncomputable def v08912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 4 ⟨6, 1783, 0, 0, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08913. -/
noncomputable def v08913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 5 ⟨6, 1783, 0, 0, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08914. -/
noncomputable def v08914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 6 ⟨6, 1783, 0, 0, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08915. -/
noncomputable def v08915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 7 ⟨6, 1783, 0, 1, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08916. -/
noncomputable def v08916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 8 ⟨6, 1783, 0, 1, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08917. -/
noncomputable def v08917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 9 ⟨6, 1783, 0, 1, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08918. -/
noncomputable def v08918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 10 ⟨6, 1783, 0, 1, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08919. -/
noncomputable def v08919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 11 ⟨6, 1783, 0, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08920. -/
noncomputable def v08920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 12 ⟨6, 1783, 0, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08921. -/
noncomputable def v08921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 13 ⟨6, 1783, 0, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08922. -/
noncomputable def v08922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 14 ⟨6, 1783, 0, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08923. -/
noncomputable def v08923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 15 ⟨6, 1783, 0, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08924. -/
noncomputable def v08924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 16 ⟨6, 1783, 0, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08925. -/
noncomputable def v08925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 17 ⟨6, 1783, 0, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08926. -/
noncomputable def v08926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 18 ⟨6, 1783, 0, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08927. -/
noncomputable def v08927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 19 ⟨6, 1783, 0, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08928. -/
noncomputable def v08928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 20 ⟨6, 1783, 0, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08929. -/
noncomputable def v08929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 21 ⟨6, 1783, 0, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08930. -/
noncomputable def v08930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 22 ⟨6, 1783, 0, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08931. -/
noncomputable def v08931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 23 ⟨6, 1783, 0, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08932. -/
noncomputable def v08932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 24 ⟨6, 1783, 0, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08933. -/
noncomputable def v08933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 25 ⟨6, 1783, 0, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08934. -/
noncomputable def v08934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 26 ⟨6, 1783, 0, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08935. -/
noncomputable def v08935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 27 ⟨6, 1783, 0, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08936. -/
noncomputable def v08936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 28 ⟨6, 1783, 0, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08937. -/
noncomputable def v08937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 29 ⟨6, 1783, 0, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08938. -/
noncomputable def v08938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 30 ⟨6, 1783, 0, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08939. -/
noncomputable def v08939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 31 ⟨6, 1783, 0, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08940. -/
noncomputable def v08940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 32 ⟨6, 1783, 0, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08941. -/
noncomputable def v08941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 33 ⟨6, 1783, 0, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08942. -/
noncomputable def v08942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 34 ⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08943. -/
noncomputable def v08943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 35 ⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08944. -/
noncomputable def v08944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 36 ⟨6, 1783, 0, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08945. -/
noncomputable def v08945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 37 ⟨6, 1783, 0, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08946. -/
noncomputable def v08946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 38 ⟨6, 1783, 0, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08947. -/
noncomputable def v08947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 39 ⟨6, 1783, 0, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08948. -/
noncomputable def v08948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 40 ⟨6, 1783, 0, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08949. -/
noncomputable def v08949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 41 ⟨6, 1783, 0, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08950. -/
noncomputable def v08950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 42 ⟨6, 1783, 0, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08951. -/
noncomputable def v08951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 43 ⟨6, 1783, 0, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08952. -/
noncomputable def v08952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 44 ⟨6, 1783, 0, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08953. -/
noncomputable def v08953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 45 ⟨6, 1783, 0, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08954. -/
noncomputable def v08954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 46 ⟨6, 1783, 0, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08955. -/
noncomputable def v08955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 47 ⟨6, 1783, 0, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08956. -/
noncomputable def v08956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 48 ⟨6, 1783, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08957. -/
noncomputable def v08957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 49 ⟨6, 1783, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08958. -/
noncomputable def v08958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 50 ⟨6, 1783, 0, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08959. -/
noncomputable def v08959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 51 ⟨6, 1783, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08960. -/
noncomputable def v08960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 52 ⟨6, 1783, 0, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08961. -/
noncomputable def v08961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 53 ⟨6, 1783, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08962. -/
noncomputable def v08962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 54 ⟨6, 1783, 0, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08963. -/
noncomputable def v08963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 55 ⟨6, 1783, 0, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08964. -/
noncomputable def v08964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 56 ⟨6, 1783, 0, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08965. -/
noncomputable def v08965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 57 ⟨6, 1783, 0, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08966. -/
noncomputable def v08966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 58 ⟨6, 1783, 0, 10, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08967. -/
noncomputable def v08967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 59 ⟨6, 1783, 0, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08968. -/
noncomputable def v08968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 60 ⟨6, 1783, 0, 10, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08969. -/
noncomputable def v08969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 61 ⟨6, 1783, 0, 10, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08970. -/
noncomputable def v08970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 62 ⟨6, 1783, 2, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08971. -/
noncomputable def v08971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 63 ⟨6, 1783, 2, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08972. -/
noncomputable def v08972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 64 ⟨6, 1783, 2, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08973. -/
noncomputable def v08973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 65 ⟨6, 1783, 2, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08974. -/
noncomputable def v08974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 66 ⟨6, 1783, 2, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08975. -/
noncomputable def v08975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 67 ⟨6, 1783, 2, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08976. -/
noncomputable def v08976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 68 ⟨6, 1783, 2, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08977. -/
noncomputable def v08977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 69 ⟨6, 1783, 2, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08978. -/
noncomputable def v08978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 70 ⟨6, 1783, 2, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08979. -/
noncomputable def v08979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 71 ⟨6, 1783, 2, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08980. -/
noncomputable def v08980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 72 ⟨6, 1783, 2, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08981. -/
noncomputable def v08981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 73 ⟨6, 1783, 2, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08982. -/
noncomputable def v08982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 74 ⟨6, 1783, 2, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08983. -/
noncomputable def v08983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 75 ⟨6, 1783, 2, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08984. -/
noncomputable def v08984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 76 ⟨6, 1783, 2, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08985. -/
noncomputable def v08985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 77 ⟨6, 1783, 2, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08986. -/
noncomputable def v08986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 78 ⟨6, 1783, 2, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08987. -/
noncomputable def v08987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 79 ⟨6, 1783, 2, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08988. -/
noncomputable def v08988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 80 ⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08989. -/
noncomputable def v08989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 81 ⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08990. -/
noncomputable def v08990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 82 ⟨6, 1783, 2, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08991. -/
noncomputable def v08991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 83 ⟨6, 1783, 2, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08992. -/
noncomputable def v08992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 84 ⟨6, 1783, 2, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08993. -/
noncomputable def v08993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 85 ⟨6, 1783, 2, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08994. -/
noncomputable def v08994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 86 ⟨6, 1783, 2, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08995. -/
noncomputable def v08995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 87 ⟨6, 1783, 2, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08996. -/
noncomputable def v08996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 88 ⟨6, 1783, 2, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08997. -/
noncomputable def v08997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 89 ⟨6, 1783, 2, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08998. -/
noncomputable def v08998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 90 ⟨6, 1783, 2, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08999. -/
noncomputable def v08999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 91 ⟨6, 1783, 2, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09000. -/
noncomputable def v09000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 92 ⟨6, 1783, 2, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09001. -/
noncomputable def v09001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 93 ⟨6, 1783, 2, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09002. -/
noncomputable def v09002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 94 ⟨6, 1783, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09003. -/
noncomputable def v09003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 95 ⟨6, 1783, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09004. -/
noncomputable def v09004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 96 ⟨6, 1783, 4, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09005. -/
noncomputable def v09005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 97 ⟨6, 1783, 4, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09006. -/
noncomputable def v09006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 98 ⟨6, 1783, 4, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09007. -/
noncomputable def v09007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 99 ⟨6, 1783, 4, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09008. -/
noncomputable def v09008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 100 ⟨6, 1783, 4, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09009. -/
noncomputable def v09009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 101 ⟨6, 1783, 4, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09010. -/
noncomputable def v09010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 102 ⟨6, 1783, 4, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09011. -/
noncomputable def v09011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 103 ⟨6, 1783, 4, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09012. -/
noncomputable def v09012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 104 ⟨6, 1783, 4, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09013. -/
noncomputable def v09013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 105 ⟨6, 1783, 4, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09014. -/
noncomputable def v09014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 106 ⟨6, 1783, 4, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09015. -/
noncomputable def v09015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 107 ⟨6, 1783, 4, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09016. -/
noncomputable def v09016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 108 ⟨6, 1783, 4, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09017. -/
noncomputable def v09017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 109 ⟨6, 1783, 4, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09018. -/
noncomputable def v09018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 110 ⟨6, 1783, 4, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09019. -/
noncomputable def v09019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 111 ⟨6, 1783, 4, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09020. -/
noncomputable def v09020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 112 ⟨6, 1783, 4, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09021. -/
noncomputable def v09021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 113 ⟨6, 1783, 4, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09022. -/
noncomputable def v09022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 114 ⟨6, 1783, 4, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09023. -/
noncomputable def v09023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 115 ⟨6, 1783, 4, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09024. -/
noncomputable def v09024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 116 ⟨6, 1783, 4, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09025. -/
noncomputable def v09025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 117 ⟨6, 1783, 4, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09026. -/
noncomputable def v09026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 118 ⟨6, 1783, 4, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09027. -/
noncomputable def v09027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 119 ⟨6, 1783, 4, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09028. -/
noncomputable def v09028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 120 ⟨6, 1783, 5, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09029. -/
noncomputable def v09029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 121 ⟨6, 1783, 5, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09030. -/
noncomputable def v09030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 122 ⟨6, 1783, 5, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09031. -/
noncomputable def v09031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 123 ⟨6, 1783, 5, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09032. -/
noncomputable def v09032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 124 ⟨6, 1783, 5, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09033. -/
noncomputable def v09033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 125 ⟨6, 1783, 5, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09034. -/
noncomputable def v09034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 126 ⟨6, 1783, 5, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09035. -/
noncomputable def v09035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 127 ⟨6, 1783, 5, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09036. -/
noncomputable def v09036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 128 ⟨6, 1783, 5, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09037. -/
noncomputable def v09037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 129 ⟨6, 1783, 5, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09038. -/
noncomputable def v09038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 130 ⟨6, 1783, 5, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09039. -/
noncomputable def v09039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 131 ⟨6, 1783, 5, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09040. -/
noncomputable def v09040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 132 ⟨6, 1783, 5, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09041. -/
noncomputable def v09041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 133 ⟨6, 1783, 5, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09042. -/
noncomputable def v09042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 134 ⟨6, 1783, 5, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09043. -/
noncomputable def v09043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 135 ⟨6, 1783, 5, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09044. -/
noncomputable def v09044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 136 ⟨6, 1783, 5, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09045. -/
noncomputable def v09045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 137 ⟨6, 1783, 5, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09046. -/
noncomputable def v09046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 138 ⟨6, 1783, 5, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09047. -/
noncomputable def v09047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 139 ⟨6, 1783, 5, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09048. -/
noncomputable def v09048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 140 ⟨6, 1783, 6, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09049. -/
noncomputable def v09049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 141 ⟨6, 1783, 6, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09050. -/
noncomputable def v09050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 142 ⟨6, 1783, 6, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09051. -/
noncomputable def v09051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 143 ⟨6, 1783, 6, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09052. -/
noncomputable def v09052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 144 ⟨6, 1783, 6, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09053. -/
noncomputable def v09053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 145 ⟨6, 1783, 6, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09054. -/
noncomputable def v09054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 146 ⟨6, 1783, 6, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09055. -/
noncomputable def v09055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 147 ⟨6, 1783, 6, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09056. -/
noncomputable def v09056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 148 ⟨6, 1783, 6, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09057. -/
noncomputable def v09057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 149 ⟨6, 1783, 6, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09058. -/
noncomputable def v09058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 150 ⟨6, 1783, 6, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09059. -/
noncomputable def v09059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 151 ⟨6, 1783, 6, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09060. -/
noncomputable def v09060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 152 ⟨6, 1783, 6, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09061. -/
noncomputable def v09061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 153 ⟨6, 1783, 6, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09062. -/
noncomputable def v09062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 154 ⟨6, 1783, 6, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09063. -/
noncomputable def v09063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 155 ⟨6, 1783, 6, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09064. -/
noncomputable def v09064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 156 ⟨6, 1783, 6, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09065. -/
noncomputable def v09065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 157 ⟨6, 1783, 6, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09066. -/
noncomputable def v09066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 158 ⟨6, 1783, 6, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09067. -/
noncomputable def v09067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 159 ⟨6, 1783, 6, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09068. -/
noncomputable def v09068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 160 ⟨6, 1783, 6, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09069. -/
noncomputable def v09069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 161 ⟨6, 1783, 6, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09070. -/
noncomputable def v09070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 162 ⟨6, 1783, 6, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09071. -/
noncomputable def v09071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 163 ⟨6, 1783, 6, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09072. -/
noncomputable def v09072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 164 ⟨6, 1783, 6, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09073. -/
noncomputable def v09073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 165 ⟨6, 1783, 6, 10, #[0, 1, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09074. -/
noncomputable def v09074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 166 ⟨6, 1783, 6, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09075. -/
noncomputable def v09075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 167 ⟨6, 1783, 7, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09076. -/
noncomputable def v09076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 168 ⟨6, 1783, 7, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09077. -/
noncomputable def v09077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 169 ⟨6, 1783, 7, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09078. -/
noncomputable def v09078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 170 ⟨6, 1783, 7, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09079. -/
noncomputable def v09079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 171 ⟨6, 1783, 7, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09080. -/
noncomputable def v09080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 172 ⟨6, 1783, 7, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09081. -/
noncomputable def v09081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 173 ⟨6, 1783, 7, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09082. -/
noncomputable def v09082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 174 ⟨6, 1783, 7, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09083. -/
noncomputable def v09083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 175 ⟨6, 1783, 7, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09084. -/
noncomputable def v09084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 176 ⟨6, 1783, 7, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09085. -/
noncomputable def v09085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 177 ⟨6, 1783, 7, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09086. -/
noncomputable def v09086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 178 ⟨6, 1783, 7, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09087. -/
noncomputable def v09087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1783
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid 179 ⟨6, 1783, 7, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09088. -/
noncomputable def v09088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 0 ⟨6, 1788, 2, 2, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09089. -/
noncomputable def v09089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 1 ⟨6, 1788, 2, 2, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09090. -/
noncomputable def v09090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 2 ⟨6, 1788, 2, 2, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09091. -/
noncomputable def v09091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 3 ⟨6, 1788, 2, 2, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09092. -/
noncomputable def v09092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 4 ⟨6, 1788, 2, 2, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09093. -/
noncomputable def v09093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 5 ⟨6, 1788, 2, 2, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09094. -/
noncomputable def v09094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 6 ⟨6, 1788, 2, 3, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09095. -/
noncomputable def v09095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 7 ⟨6, 1788, 2, 3, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09096. -/
noncomputable def v09096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 8 ⟨6, 1788, 2, 3, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09097. -/
noncomputable def v09097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 9 ⟨6, 1788, 2, 3, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09098. -/
noncomputable def v09098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 10 ⟨6, 1788, 2, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09099. -/
noncomputable def v09099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 11 ⟨6, 1788, 2, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09100. -/
noncomputable def v09100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 12 ⟨6, 1788, 2, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09101. -/
noncomputable def v09101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 13 ⟨6, 1788, 2, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09102. -/
noncomputable def v09102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 14 ⟨6, 1788, 2, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09103. -/
noncomputable def v09103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 15 ⟨6, 1788, 2, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09104. -/
noncomputable def v09104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 16 ⟨6, 1788, 2, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09105. -/
noncomputable def v09105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 17 ⟨6, 1788, 2, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09106. -/
noncomputable def v09106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 18 ⟨6, 1788, 2, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09107. -/
noncomputable def v09107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 19 ⟨6, 1788, 2, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09108. -/
noncomputable def v09108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 20 ⟨6, 1788, 2, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09109. -/
noncomputable def v09109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 21 ⟨6, 1788, 2, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09110. -/
noncomputable def v09110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 22 ⟨6, 1788, 2, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09111. -/
noncomputable def v09111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 23 ⟨6, 1788, 2, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09112. -/
noncomputable def v09112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 24 ⟨6, 1788, 2, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09113. -/
noncomputable def v09113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 25 ⟨6, 1788, 2, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09114. -/
noncomputable def v09114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 26 ⟨6, 1788, 2, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09115. -/
noncomputable def v09115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 27 ⟨6, 1788, 2, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09116. -/
noncomputable def v09116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 28 ⟨6, 1788, 2, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09117. -/
noncomputable def v09117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 29 ⟨6, 1788, 2, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09118. -/
noncomputable def v09118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 30 ⟨6, 1788, 2, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09119. -/
noncomputable def v09119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 31 ⟨6, 1788, 2, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09120. -/
noncomputable def v09120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 32 ⟨6, 1788, 2, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09121. -/
noncomputable def v09121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 33 ⟨6, 1788, 2, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09122. -/
noncomputable def v09122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 34 ⟨6, 1788, 2, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09123. -/
noncomputable def v09123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 35 ⟨6, 1788, 2, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09124. -/
noncomputable def v09124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 36 ⟨6, 1788, 2, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09125. -/
noncomputable def v09125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 37 ⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09126. -/
noncomputable def v09126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 38 ⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09127. -/
noncomputable def v09127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 39 ⟨6, 1788, 4, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09128. -/
noncomputable def v09128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 40 ⟨6, 1788, 4, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09129. -/
noncomputable def v09129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 41 ⟨6, 1788, 4, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09130. -/
noncomputable def v09130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 42 ⟨6, 1788, 4, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09131. -/
noncomputable def v09131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 43 ⟨6, 1788, 4, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09132. -/
noncomputable def v09132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 44 ⟨6, 1788, 4, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09133. -/
noncomputable def v09133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 45 ⟨6, 1788, 4, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09134. -/
noncomputable def v09134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 46 ⟨6, 1788, 4, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09135. -/
noncomputable def v09135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 47 ⟨6, 1788, 4, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09136. -/
noncomputable def v09136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 48 ⟨6, 1788, 4, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09137. -/
noncomputable def v09137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 49 ⟨6, 1788, 4, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09138. -/
noncomputable def v09138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 50 ⟨6, 1788, 4, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09139. -/
noncomputable def v09139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 51 ⟨6, 1788, 4, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09140. -/
noncomputable def v09140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 52 ⟨6, 1788, 4, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09141. -/
noncomputable def v09141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 53 ⟨6, 1788, 4, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09142. -/
noncomputable def v09142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 54 ⟨6, 1788, 5, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09143. -/
noncomputable def v09143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 55 ⟨6, 1788, 5, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09144. -/
noncomputable def v09144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 56 ⟨6, 1788, 5, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09145. -/
noncomputable def v09145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 57 ⟨6, 1788, 5, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09146. -/
noncomputable def v09146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 58 ⟨6, 1788, 5, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09147. -/
noncomputable def v09147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 59 ⟨6, 1788, 5, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09148. -/
noncomputable def v09148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 60 ⟨6, 1788, 5, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09149. -/
noncomputable def v09149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 61 ⟨6, 1788, 5, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09150. -/
noncomputable def v09150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 62 ⟨6, 1788, 5, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09151. -/
noncomputable def v09151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 63 ⟨6, 1788, 5, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09152. -/
noncomputable def v09152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 64 ⟨6, 1788, 5, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09153. -/
noncomputable def v09153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 65 ⟨6, 1788, 5, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09154. -/
noncomputable def v09154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 66 ⟨6, 1788, 6, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09155. -/
noncomputable def v09155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 67 ⟨6, 1788, 6, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09156. -/
noncomputable def v09156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 68 ⟨6, 1788, 6, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09157. -/
noncomputable def v09157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 69 ⟨6, 1788, 6, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09158. -/
noncomputable def v09158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 70 ⟨6, 1788, 6, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09159. -/
noncomputable def v09159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 71 ⟨6, 1788, 6, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09160. -/
noncomputable def v09160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 72 ⟨6, 1788, 6, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09161. -/
noncomputable def v09161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 73 ⟨6, 1788, 6, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09162. -/
noncomputable def v09162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 74 ⟨6, 1788, 6, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09163. -/
noncomputable def v09163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 75 ⟨6, 1788, 6, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09164. -/
noncomputable def v09164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 76 ⟨6, 1788, 6, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09165. -/
noncomputable def v09165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 77 ⟨6, 1788, 6, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09166. -/
noncomputable def v09166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 78 ⟨6, 1788, 6, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09167. -/
noncomputable def v09167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 79 ⟨6, 1788, 6, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09168. -/
noncomputable def v09168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 80 ⟨6, 1788, 6, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09169. -/
noncomputable def v09169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 81 ⟨6, 1788, 6, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09170. -/
noncomputable def v09170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 82 ⟨6, 1788, 6, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09171. -/
noncomputable def v09171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 83 ⟨6, 1788, 6, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09172. -/
noncomputable def v09172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 84 ⟨6, 1788, 6, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09173. -/
noncomputable def v09173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 85 ⟨6, 1788, 6, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09174. -/
noncomputable def v09174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 86 ⟨6, 1788, 6, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09175. -/
noncomputable def v09175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 87 ⟨6, 1788, 6, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09176. -/
noncomputable def v09176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 88 ⟨6, 1788, 6, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09177. -/
noncomputable def v09177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1788
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid 89 ⟨6, 1788, 6, 10, #[1, 0, 0, 0, 0,
    0]⟩ rfl
end EN.Certificate.SharedKeys
