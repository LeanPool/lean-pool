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
/-- The canonical keys on 7 active vertices and adjacency mask 2558. -/
noncomputable def group7Mask2558 : List PatternKey := [⟨7, 2558, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2558, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2558, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2558, 1,
    4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2558, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2558, 1, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 2558, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2558, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 2558, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2558, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 2558, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2558, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2558,
    3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2558, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2558, 4, 5, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2558, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2558, 4, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 2558, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2558, 6, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 2558, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2558, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2558, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2558, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2558, 8,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2558, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2558_valid : ∀ k ∈ group7Mask2558, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2558 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16616. -/
noncomputable def v16616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2558 group7_2558_valid 0 ⟨7, 2558, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16617. -/
noncomputable def v16617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2558 group7_2558_valid 1 ⟨7, 2558, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16618. -/
noncomputable def v16618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2558 group7_2558_valid 2 ⟨7, 2558, 1, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16619. -/
noncomputable def v16619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2558 group7_2558_valid 3 ⟨7, 2558, 1, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16620. -/
noncomputable def v16620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2558 group7_2558_valid 4 ⟨7, 2558, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16621. -/
noncomputable def v16621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2558 group7_2558_valid 5 ⟨7, 2558, 1, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16622. -/
noncomputable def v16622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2558 group7_2558_valid 6 ⟨7, 2558, 1, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16623. -/
noncomputable def v16623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2558 group7_2558_valid 7 ⟨7, 2558, 1, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16624. -/
noncomputable def v16624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2558 group7_2558_valid 8 ⟨7, 2558, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16625. -/
noncomputable def v16625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2558 group7_2558_valid 9 ⟨7, 2558, 3, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16626. -/
noncomputable def v16626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2558 group7_2558_valid 10 ⟨7, 2558, 3, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16627. -/
noncomputable def v16627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2558 group7_2558_valid 11 ⟨7, 2558, 3, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16628. -/
noncomputable def v16628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2558 group7_2558_valid 12 ⟨7, 2558, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16629. -/
noncomputable def v16629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2558 group7_2558_valid 13 ⟨7, 2558, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16630. -/
noncomputable def v16630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2558 group7_2558_valid 14 ⟨7, 2558, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16631. -/
noncomputable def v16631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2558 group7_2558_valid 15 ⟨7, 2558, 4, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16632. -/
noncomputable def v16632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2558 group7_2558_valid 16 ⟨7, 2558, 4, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16633. -/
noncomputable def v16633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2558 group7_2558_valid 17 ⟨7, 2558, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16634. -/
noncomputable def v16634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2558 group7_2558_valid 18 ⟨7, 2558, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16635. -/
noncomputable def v16635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2558 group7_2558_valid 19 ⟨7, 2558, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16636. -/
noncomputable def v16636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2558 group7_2558_valid 20 ⟨7, 2558, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16637. -/
noncomputable def v16637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2558 group7_2558_valid 21 ⟨7, 2558, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16638. -/
noncomputable def v16638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2558 group7_2558_valid 22 ⟨7, 2558, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16639. -/
noncomputable def v16639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2558 group7_2558_valid 23 ⟨7, 2558, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16640. -/
noncomputable def v16640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2558 group7_2558_valid 24 ⟨7, 2558, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2559. -/
noncomputable def group7Mask2559 : List PatternKey := [⟨7, 2559, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2559, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2559, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2559, 0,
    4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2559, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2559, 0, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 2559, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2559, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 2559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2559, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 2559, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2559, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2559,
    1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2559, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2559, 1, 11, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2559, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2559, 3, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 2559, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2559, 3, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 2559, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2559, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2559, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2559, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2559, 4,
    8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2559, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2559, 6, 6, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2559, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2559, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2559, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2559, 8, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 2559, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2559, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2559_valid : ∀ k ∈ group7Mask2559, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2559 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16641. -/
noncomputable def v16641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 0 ⟨7, 2559, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16642. -/
noncomputable def v16642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 1 ⟨7, 2559, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16643. -/
noncomputable def v16643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 2 ⟨7, 2559, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16644. -/
noncomputable def v16644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 3 ⟨7, 2559, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16645. -/
noncomputable def v16645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 4 ⟨7, 2559, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16646. -/
noncomputable def v16646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 5 ⟨7, 2559, 0, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16647. -/
noncomputable def v16647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 6 ⟨7, 2559, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16648. -/
noncomputable def v16648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 7 ⟨7, 2559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16649. -/
noncomputable def v16649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 8 ⟨7, 2559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16650. -/
noncomputable def v16650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 9 ⟨7, 2559, 1, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16651. -/
noncomputable def v16651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 10 ⟨7, 2559, 1, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16652. -/
noncomputable def v16652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 11 ⟨7, 2559, 1, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16653. -/
noncomputable def v16653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 12 ⟨7, 2559, 1, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16654. -/
noncomputable def v16654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 13 ⟨7, 2559, 1, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16655. -/
noncomputable def v16655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 14 ⟨7, 2559, 1, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16656. -/
noncomputable def v16656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 15 ⟨7, 2559, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16657. -/
noncomputable def v16657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 16 ⟨7, 2559, 3, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16658. -/
noncomputable def v16658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 17 ⟨7, 2559, 3, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16659. -/
noncomputable def v16659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 18 ⟨7, 2559, 3, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16660. -/
noncomputable def v16660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 19 ⟨7, 2559, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16661. -/
noncomputable def v16661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 20 ⟨7, 2559, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16662. -/
noncomputable def v16662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 21 ⟨7, 2559, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16663. -/
noncomputable def v16663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 22 ⟨7, 2559, 4, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16664. -/
noncomputable def v16664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 23 ⟨7, 2559, 4, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16665. -/
noncomputable def v16665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 24 ⟨7, 2559, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16666. -/
noncomputable def v16666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 25 ⟨7, 2559, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16667. -/
noncomputable def v16667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 26 ⟨7, 2559, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16668. -/
noncomputable def v16668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 27 ⟨7, 2559, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16669. -/
noncomputable def v16669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 28 ⟨7, 2559, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16670. -/
noncomputable def v16670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 29 ⟨7, 2559, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16671. -/
noncomputable def v16671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 30 ⟨7, 2559, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16672. -/
noncomputable def v16672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2559 group7_2559_valid 31 ⟨7, 2559, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2858. -/
noncomputable def group7Mask2858 : List PatternKey := [⟨7, 2858, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2858, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2858, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2858, 1,
    8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2858, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2858, 1, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2858, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2858, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2858, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2858, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 2858, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2858, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2858,
    5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2858, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2858, 5, 11, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2858, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2858, 8, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 2858, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2858, 9, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 2858, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2858, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2858_valid : ∀ k ∈ group7Mask2858, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2858 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16673. -/
noncomputable def v16673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2858 group7_2858_valid 0 ⟨7, 2858, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16674. -/
noncomputable def v16674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2858 group7_2858_valid 1 ⟨7, 2858, 1, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16675. -/
noncomputable def v16675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2858 group7_2858_valid 2 ⟨7, 2858, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16676. -/
noncomputable def v16676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2858 group7_2858_valid 3 ⟨7, 2858, 1, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16677. -/
noncomputable def v16677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2858 group7_2858_valid 4 ⟨7, 2858, 1, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16678. -/
noncomputable def v16678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2858 group7_2858_valid 5 ⟨7, 2858, 1, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16679. -/
noncomputable def v16679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2858 group7_2858_valid 6 ⟨7, 2858, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16680. -/
noncomputable def v16680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2858 group7_2858_valid 7 ⟨7, 2858, 3, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16681. -/
noncomputable def v16681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2858 group7_2858_valid 8 ⟨7, 2858, 3, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16682. -/
noncomputable def v16682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2858 group7_2858_valid 9 ⟨7, 2858, 3, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16683. -/
noncomputable def v16683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2858 group7_2858_valid 10 ⟨7, 2858, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16684. -/
noncomputable def v16684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2858 group7_2858_valid 11 ⟨7, 2858, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16685. -/
noncomputable def v16685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2858 group7_2858_valid 12 ⟨7, 2858, 5, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16686. -/
noncomputable def v16686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2858 group7_2858_valid 13 ⟨7, 2858, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16687. -/
noncomputable def v16687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2858 group7_2858_valid 14 ⟨7, 2858, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16688. -/
noncomputable def v16688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2858 group7_2858_valid 15 ⟨7, 2858, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16689. -/
noncomputable def v16689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2858 group7_2858_valid 16 ⟨7, 2858, 8, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16690. -/
noncomputable def v16690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2858 group7_2858_valid 17 ⟨7, 2858, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16691. -/
noncomputable def v16691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2858 group7_2858_valid 18 ⟨7, 2858, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16692. -/
noncomputable def v16692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2858 group7_2858_valid 19 ⟨7, 2858, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16693. -/
noncomputable def v16693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2858 group7_2858_valid 20 ⟨7, 2858, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2859. -/
noncomputable def group7Mask2859 : List PatternKey := [⟨7, 2859, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2859, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2859, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2859, 0,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2859, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2859, 0, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 2859, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2859, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 2859, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2859, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 2859, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2859, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2859,
    1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2859, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2859, 3, 5, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2859, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2859, 3, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 2859, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2859, 5, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 2859, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2859, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2859, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2859, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2859, 8,
    9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2859, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2859, 9, 9, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2859, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2859, 11, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩]
theorem group7_2859_valid : ∀ k ∈ group7Mask2859, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2859 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16694. -/
noncomputable def v16694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2859 group7_2859_valid 0 ⟨7, 2859, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16695. -/
noncomputable def v16695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2859 group7_2859_valid 1 ⟨7, 2859, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16696. -/
noncomputable def v16696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2859 group7_2859_valid 2 ⟨7, 2859, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16697. -/
noncomputable def v16697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2859 group7_2859_valid 3 ⟨7, 2859, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16698. -/
noncomputable def v16698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2859 group7_2859_valid 4 ⟨7, 2859, 0, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16699. -/
noncomputable def v16699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2859 group7_2859_valid 5 ⟨7, 2859, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16700. -/
noncomputable def v16700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2859 group7_2859_valid 6 ⟨7, 2859, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16701. -/
noncomputable def v16701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2859 group7_2859_valid 7 ⟨7, 2859, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16702. -/
noncomputable def v16702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2859 group7_2859_valid 8 ⟨7, 2859, 1, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16703. -/
noncomputable def v16703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2859 group7_2859_valid 9 ⟨7, 2859, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16704. -/
noncomputable def v16704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2859 group7_2859_valid 10 ⟨7, 2859, 1, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16705. -/
noncomputable def v16705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2859 group7_2859_valid 11 ⟨7, 2859, 1, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16706. -/
noncomputable def v16706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2859 group7_2859_valid 12 ⟨7, 2859, 1, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16707. -/
noncomputable def v16707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2859 group7_2859_valid 13 ⟨7, 2859, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16708. -/
noncomputable def v16708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2859 group7_2859_valid 14 ⟨7, 2859, 3, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16709. -/
noncomputable def v16709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2859 group7_2859_valid 15 ⟨7, 2859, 3, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16710. -/
noncomputable def v16710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2859 group7_2859_valid 16 ⟨7, 2859, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16711. -/
noncomputable def v16711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2859 group7_2859_valid 17 ⟨7, 2859, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16712. -/
noncomputable def v16712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2859 group7_2859_valid 18 ⟨7, 2859, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16713. -/
noncomputable def v16713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2859 group7_2859_valid 19 ⟨7, 2859, 5, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16714. -/
noncomputable def v16714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2859 group7_2859_valid 20 ⟨7, 2859, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16715. -/
noncomputable def v16715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2859 group7_2859_valid 21 ⟨7, 2859, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16716. -/
noncomputable def v16716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2859 group7_2859_valid 22 ⟨7, 2859, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16717. -/
noncomputable def v16717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2859 group7_2859_valid 23 ⟨7, 2859, 8, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16718. -/
noncomputable def v16718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2859 group7_2859_valid 24 ⟨7, 2859, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16719. -/
noncomputable def v16719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2859 group7_2859_valid 25 ⟨7, 2859, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16720. -/
noncomputable def v16720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2859 group7_2859_valid 26 ⟨7, 2859, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16721. -/
noncomputable def v16721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2859 group7_2859_valid 27 ⟨7, 2859, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2862. -/
noncomputable def group7Mask2862 : List PatternKey := [⟨7, 2862, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2862, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2862, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2862, 1,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2862, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2862, 1, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 2862, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2862, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 2862, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2862, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 2862, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2862, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2862,
    5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2862, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2862, 5, 9, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2862, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2862, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2862, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2862, 8, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 2862, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2862, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2862, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2862_valid : ∀ k ∈ group7Mask2862, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2862 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16722. -/
noncomputable def v16722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2862 group7_2862_valid 0 ⟨7, 2862, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16723. -/
noncomputable def v16723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2862 group7_2862_valid 1 ⟨7, 2862, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16724. -/
noncomputable def v16724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2862 group7_2862_valid 2 ⟨7, 2862, 1, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16725. -/
noncomputable def v16725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2862 group7_2862_valid 3 ⟨7, 2862, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16726. -/
noncomputable def v16726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2862 group7_2862_valid 4 ⟨7, 2862, 1, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16727. -/
noncomputable def v16727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2862 group7_2862_valid 5 ⟨7, 2862, 1, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16728. -/
noncomputable def v16728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2862 group7_2862_valid 6 ⟨7, 2862, 1, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16729. -/
noncomputable def v16729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2862 group7_2862_valid 7 ⟨7, 2862, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16730. -/
noncomputable def v16730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2862 group7_2862_valid 8 ⟨7, 2862, 3, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16731. -/
noncomputable def v16731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2862 group7_2862_valid 9 ⟨7, 2862, 3, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16732. -/
noncomputable def v16732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2862 group7_2862_valid 10 ⟨7, 2862, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16733. -/
noncomputable def v16733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2862 group7_2862_valid 11 ⟨7, 2862, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16734. -/
noncomputable def v16734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2862 group7_2862_valid 12 ⟨7, 2862, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16735. -/
noncomputable def v16735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2862 group7_2862_valid 13 ⟨7, 2862, 5, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16736. -/
noncomputable def v16736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2862 group7_2862_valid 14 ⟨7, 2862, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16737. -/
noncomputable def v16737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2862 group7_2862_valid 15 ⟨7, 2862, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16738. -/
noncomputable def v16738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2862 group7_2862_valid 16 ⟨7, 2862, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16739. -/
noncomputable def v16739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2862 group7_2862_valid 17 ⟨7, 2862, 8, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16740. -/
noncomputable def v16740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2862 group7_2862_valid 18 ⟨7, 2862, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16741. -/
noncomputable def v16741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2862 group7_2862_valid 19 ⟨7, 2862, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16742. -/
noncomputable def v16742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2862 group7_2862_valid 20 ⟨7, 2862, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16743. -/
noncomputable def v16743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2862 group7_2862_valid 21 ⟨7, 2862, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2863. -/
noncomputable def group7Mask2863 : List PatternKey := [⟨7, 2863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2863, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2863, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2863, 0,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2863, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2863, 0, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 2863, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2863, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 2863, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2863, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 2863, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2863, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2863,
    1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2863, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2863, 3, 3, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2863, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2863, 3, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 2863, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2863, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 2863, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2863, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2863, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2863, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2863, 8,
    8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2863, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2863, 8, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2863, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2863, 9, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2863_valid : ∀ k ∈ group7Mask2863, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2863 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16744. -/
noncomputable def v16744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2863 group7_2863_valid 0 ⟨7, 2863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16745. -/
noncomputable def v16745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2863 group7_2863_valid 1 ⟨7, 2863, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16746. -/
noncomputable def v16746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2863 group7_2863_valid 2 ⟨7, 2863, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16747. -/
noncomputable def v16747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2863 group7_2863_valid 3 ⟨7, 2863, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16748. -/
noncomputable def v16748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2863 group7_2863_valid 4 ⟨7, 2863, 0, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16749. -/
noncomputable def v16749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2863 group7_2863_valid 5 ⟨7, 2863, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16750. -/
noncomputable def v16750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2863 group7_2863_valid 6 ⟨7, 2863, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16751. -/
noncomputable def v16751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2863 group7_2863_valid 7 ⟨7, 2863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16752. -/
noncomputable def v16752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2863 group7_2863_valid 8 ⟨7, 2863, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16753. -/
noncomputable def v16753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2863 group7_2863_valid 9 ⟨7, 2863, 1, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16754. -/
noncomputable def v16754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2863 group7_2863_valid 10 ⟨7, 2863, 1, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16755. -/
noncomputable def v16755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2863 group7_2863_valid 11 ⟨7, 2863, 1, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16756. -/
noncomputable def v16756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2863 group7_2863_valid 12 ⟨7, 2863, 1, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16757. -/
noncomputable def v16757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2863 group7_2863_valid 13 ⟨7, 2863, 1, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16758. -/
noncomputable def v16758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2863 group7_2863_valid 14 ⟨7, 2863, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16759. -/
noncomputable def v16759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2863 group7_2863_valid 15 ⟨7, 2863, 3, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16760. -/
noncomputable def v16760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2863 group7_2863_valid 16 ⟨7, 2863, 3, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16761. -/
noncomputable def v16761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2863 group7_2863_valid 17 ⟨7, 2863, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16762. -/
noncomputable def v16762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2863 group7_2863_valid 18 ⟨7, 2863, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16763. -/
noncomputable def v16763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2863 group7_2863_valid 19 ⟨7, 2863, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16764. -/
noncomputable def v16764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2863 group7_2863_valid 20 ⟨7, 2863, 5, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16765. -/
noncomputable def v16765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2863 group7_2863_valid 21 ⟨7, 2863, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16766. -/
noncomputable def v16766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2863 group7_2863_valid 22 ⟨7, 2863, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16767. -/
noncomputable def v16767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2863 group7_2863_valid 23 ⟨7, 2863, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16768. -/
noncomputable def v16768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2863 group7_2863_valid 24 ⟨7, 2863, 8, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16769. -/
noncomputable def v16769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2863 group7_2863_valid 25 ⟨7, 2863, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16770. -/
noncomputable def v16770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2863 group7_2863_valid 26 ⟨7, 2863, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16771. -/
noncomputable def v16771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2863 group7_2863_valid 27 ⟨7, 2863, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16772. -/
noncomputable def v16772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2863 group7_2863_valid 28 ⟨7, 2863, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2874. -/
noncomputable def group7Mask2874 : List PatternKey := [⟨7, 2874, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2874, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2874, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2874, 1,
    8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2874, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2874, 3, 3, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2874, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2874, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2874, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2874, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 2874, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2874, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2874,
    5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2874, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2874, 8, 8, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2874, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2874, 8, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 2874, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2874_valid : ∀ k ∈ group7Mask2874, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2874 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16773. -/
noncomputable def v16773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2874 group7_2874_valid 0 ⟨7, 2874, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16774. -/
noncomputable def v16774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2874 group7_2874_valid 1 ⟨7, 2874, 1, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16775. -/
noncomputable def v16775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2874 group7_2874_valid 2 ⟨7, 2874, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16776. -/
noncomputable def v16776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2874 group7_2874_valid 3 ⟨7, 2874, 1, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16777. -/
noncomputable def v16777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2874 group7_2874_valid 4 ⟨7, 2874, 1, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16778. -/
noncomputable def v16778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2874 group7_2874_valid 5 ⟨7, 2874, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16779. -/
noncomputable def v16779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2874 group7_2874_valid 6 ⟨7, 2874, 3, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16780. -/
noncomputable def v16780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2874 group7_2874_valid 7 ⟨7, 2874, 3, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16781. -/
noncomputable def v16781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2874 group7_2874_valid 8 ⟨7, 2874, 3, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16782. -/
noncomputable def v16782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2874 group7_2874_valid 9 ⟨7, 2874, 3, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16783. -/
noncomputable def v16783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2874 group7_2874_valid 10 ⟨7, 2874, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16784. -/
noncomputable def v16784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2874 group7_2874_valid 11 ⟨7, 2874, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16785. -/
noncomputable def v16785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2874 group7_2874_valid 12 ⟨7, 2874, 5, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16786. -/
noncomputable def v16786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2874 group7_2874_valid 13 ⟨7, 2874, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16787. -/
noncomputable def v16787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2874 group7_2874_valid 14 ⟨7, 2874, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16788. -/
noncomputable def v16788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2874 group7_2874_valid 15 ⟨7, 2874, 8, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16789. -/
noncomputable def v16789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2874 group7_2874_valid 16 ⟨7, 2874, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16790. -/
noncomputable def v16790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2874 group7_2874_valid 17 ⟨7, 2874, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2875. -/
noncomputable def group7Mask2875 : List PatternKey := [⟨7, 2875, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2875, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2875, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2875, 0,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2875, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2875, 0, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2875, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2875, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2875, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2875, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 2875, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2875, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2875,
    3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2875, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2875, 3, 8, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2875, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2875, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2875, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2875, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 2875, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2875, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2875,
    8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2875, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2875, 11, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2875_valid : ∀ k ∈ group7Mask2875, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2875 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16791. -/
noncomputable def v16791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2875 group7_2875_valid 0 ⟨7, 2875, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16792. -/
noncomputable def v16792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2875 group7_2875_valid 1 ⟨7, 2875, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16793. -/
noncomputable def v16793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2875 group7_2875_valid 2 ⟨7, 2875, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16794. -/
noncomputable def v16794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2875 group7_2875_valid 3 ⟨7, 2875, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16795. -/
noncomputable def v16795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2875 group7_2875_valid 4 ⟨7, 2875, 0, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16796. -/
noncomputable def v16796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2875 group7_2875_valid 5 ⟨7, 2875, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16797. -/
noncomputable def v16797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2875 group7_2875_valid 6 ⟨7, 2875, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16798. -/
noncomputable def v16798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2875 group7_2875_valid 7 ⟨7, 2875, 1, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16799. -/
noncomputable def v16799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2875 group7_2875_valid 8 ⟨7, 2875, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16800. -/
noncomputable def v16800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2875 group7_2875_valid 9 ⟨7, 2875, 1, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16801. -/
noncomputable def v16801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2875 group7_2875_valid 10 ⟨7, 2875, 1, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16802. -/
noncomputable def v16802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2875 group7_2875_valid 11 ⟨7, 2875, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16803. -/
noncomputable def v16803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2875 group7_2875_valid 12 ⟨7, 2875, 3, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16804. -/
noncomputable def v16804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2875 group7_2875_valid 13 ⟨7, 2875, 3, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16805. -/
noncomputable def v16805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2875 group7_2875_valid 14 ⟨7, 2875, 3, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16806. -/
noncomputable def v16806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2875 group7_2875_valid 15 ⟨7, 2875, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16807. -/
noncomputable def v16807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2875 group7_2875_valid 16 ⟨7, 2875, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16808. -/
noncomputable def v16808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2875 group7_2875_valid 17 ⟨7, 2875, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16809. -/
noncomputable def v16809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2875 group7_2875_valid 18 ⟨7, 2875, 5, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16810. -/
noncomputable def v16810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2875 group7_2875_valid 19 ⟨7, 2875, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16811. -/
noncomputable def v16811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2875 group7_2875_valid 20 ⟨7, 2875, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16812. -/
noncomputable def v16812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2875 group7_2875_valid 21 ⟨7, 2875, 8, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16813. -/
noncomputable def v16813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2875 group7_2875_valid 22 ⟨7, 2875, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16814. -/
noncomputable def v16814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2875 group7_2875_valid 23 ⟨7, 2875, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2878. -/
noncomputable def group7Mask2878 : List PatternKey := [⟨7, 2878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2878, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2878, 1,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2878, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2878, 1, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2878, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2878, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2878, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2878, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 2878, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2878, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2878,
    5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2878, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2878, 5, 11, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2878, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2878, 8, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 2878, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2878, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩]
theorem group7_2878_valid : ∀ k ∈ group7Mask2878, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2878 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16815. -/
noncomputable def v16815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2878 group7_2878_valid 0 ⟨7, 2878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16816. -/
noncomputable def v16816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2878 group7_2878_valid 1 ⟨7, 2878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16817. -/
noncomputable def v16817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2878 group7_2878_valid 2 ⟨7, 2878, 1, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16818. -/
noncomputable def v16818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2878 group7_2878_valid 3 ⟨7, 2878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16819. -/
noncomputable def v16819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2878 group7_2878_valid 4 ⟨7, 2878, 1, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16820. -/
noncomputable def v16820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2878 group7_2878_valid 5 ⟨7, 2878, 1, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16821. -/
noncomputable def v16821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2878 group7_2878_valid 6 ⟨7, 2878, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16822. -/
noncomputable def v16822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2878 group7_2878_valid 7 ⟨7, 2878, 3, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16823. -/
noncomputable def v16823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2878 group7_2878_valid 8 ⟨7, 2878, 3, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16824. -/
noncomputable def v16824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2878 group7_2878_valid 9 ⟨7, 2878, 3, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16825. -/
noncomputable def v16825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2878 group7_2878_valid 10 ⟨7, 2878, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16826. -/
noncomputable def v16826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2878 group7_2878_valid 11 ⟨7, 2878, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16827. -/
noncomputable def v16827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2878 group7_2878_valid 12 ⟨7, 2878, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16828. -/
noncomputable def v16828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2878 group7_2878_valid 13 ⟨7, 2878, 5, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16829. -/
noncomputable def v16829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2878 group7_2878_valid 14 ⟨7, 2878, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16830. -/
noncomputable def v16830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2878 group7_2878_valid 15 ⟨7, 2878, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16831. -/
noncomputable def v16831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2878 group7_2878_valid 16 ⟨7, 2878, 8, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16832. -/
noncomputable def v16832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2878 group7_2878_valid 17 ⟨7, 2878, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16833. -/
noncomputable def v16833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2878 group7_2878_valid 18 ⟨7, 2878, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2879. -/
noncomputable def group7Mask2879 : List PatternKey := [⟨7, 2879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2879, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2879, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2879, 0,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2879, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2879, 0, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2879, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2879, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 2879, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2879, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2879,
    3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2879, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2879, 3, 5, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2879, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2879, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2879, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2879, 5, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 2879, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2879, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2879, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2879, 8,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2879, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2879_valid : ∀ k ∈ group7Mask2879, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2879 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16834. -/
noncomputable def v16834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2879 group7_2879_valid 0 ⟨7, 2879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16835. -/
noncomputable def v16835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2879 group7_2879_valid 1 ⟨7, 2879, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16836. -/
noncomputable def v16836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2879 group7_2879_valid 2 ⟨7, 2879, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16837. -/
noncomputable def v16837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2879 group7_2879_valid 3 ⟨7, 2879, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16838. -/
noncomputable def v16838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2879 group7_2879_valid 4 ⟨7, 2879, 0, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16839. -/
noncomputable def v16839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2879 group7_2879_valid 5 ⟨7, 2879, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16840. -/
noncomputable def v16840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2879 group7_2879_valid 6 ⟨7, 2879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16841. -/
noncomputable def v16841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2879 group7_2879_valid 7 ⟨7, 2879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16842. -/
noncomputable def v16842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2879 group7_2879_valid 8 ⟨7, 2879, 1, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16843. -/
noncomputable def v16843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2879 group7_2879_valid 9 ⟨7, 2879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16844. -/
noncomputable def v16844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2879 group7_2879_valid 10 ⟨7, 2879, 1, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16845. -/
noncomputable def v16845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2879 group7_2879_valid 11 ⟨7, 2879, 1, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16846. -/
noncomputable def v16846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2879 group7_2879_valid 12 ⟨7, 2879, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16847. -/
noncomputable def v16847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2879 group7_2879_valid 13 ⟨7, 2879, 3, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16848. -/
noncomputable def v16848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2879 group7_2879_valid 14 ⟨7, 2879, 3, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16849. -/
noncomputable def v16849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2879 group7_2879_valid 15 ⟨7, 2879, 3, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16850. -/
noncomputable def v16850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2879 group7_2879_valid 16 ⟨7, 2879, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16851. -/
noncomputable def v16851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2879 group7_2879_valid 17 ⟨7, 2879, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16852. -/
noncomputable def v16852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2879 group7_2879_valid 18 ⟨7, 2879, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16853. -/
noncomputable def v16853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2879 group7_2879_valid 19 ⟨7, 2879, 5, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16854. -/
noncomputable def v16854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2879 group7_2879_valid 20 ⟨7, 2879, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16855. -/
noncomputable def v16855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2879 group7_2879_valid 21 ⟨7, 2879, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16856. -/
noncomputable def v16856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2879 group7_2879_valid 22 ⟨7, 2879, 8, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16857. -/
noncomputable def v16857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2879 group7_2879_valid 23 ⟨7, 2879, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16858. -/
noncomputable def v16858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2879 group7_2879_valid 24 ⟨7, 2879, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2922. -/
noncomputable def group7Mask2922 : List PatternKey := [⟨7, 2922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2922, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2922, 1,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2922, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2922, 1, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 2922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2922, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 2922, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2922, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 2922, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2922, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2922,
    5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2922, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2922, 5, 11, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2922, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2922_valid : ∀ k ∈ group7Mask2922, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2922 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16859. -/
noncomputable def v16859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2922 group7_2922_valid 0 ⟨7, 2922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16860. -/
noncomputable def v16860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2922 group7_2922_valid 1 ⟨7, 2922, 1, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16861. -/
noncomputable def v16861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2922 group7_2922_valid 2 ⟨7, 2922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16862. -/
noncomputable def v16862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2922 group7_2922_valid 3 ⟨7, 2922, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16863. -/
noncomputable def v16863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2922 group7_2922_valid 4 ⟨7, 2922, 1, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16864. -/
noncomputable def v16864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2922 group7_2922_valid 5 ⟨7, 2922, 1, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16865. -/
noncomputable def v16865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2922 group7_2922_valid 6 ⟨7, 2922, 1, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16866. -/
noncomputable def v16866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2922 group7_2922_valid 7 ⟨7, 2922, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16867. -/
noncomputable def v16867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2922 group7_2922_valid 8 ⟨7, 2922, 3, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16868. -/
noncomputable def v16868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2922 group7_2922_valid 9 ⟨7, 2922, 3, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16869. -/
noncomputable def v16869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2922 group7_2922_valid 10 ⟨7, 2922, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16870. -/
noncomputable def v16870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2922 group7_2922_valid 11 ⟨7, 2922, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16871. -/
noncomputable def v16871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2922 group7_2922_valid 12 ⟨7, 2922, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16872. -/
noncomputable def v16872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2922 group7_2922_valid 13 ⟨7, 2922, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16873. -/
noncomputable def v16873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2922 group7_2922_valid 14 ⟨7, 2922, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16874. -/
noncomputable def v16874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2922 group7_2922_valid 15 ⟨7, 2922, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2923. -/
noncomputable def group7Mask2923 : List PatternKey := [⟨7, 2923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2923, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2923, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2923, 0,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2923, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2923, 1, 1, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2923, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2923, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2923, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2923, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 2923, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2923, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2923,
    3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2923, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2923, 3, 8, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2923, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2923, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2923, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 2923, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2923, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2923_valid : ∀ k ∈ group7Mask2923, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2923 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16875. -/
noncomputable def v16875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2923 group7_2923_valid 0 ⟨7, 2923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16876. -/
noncomputable def v16876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2923 group7_2923_valid 1 ⟨7, 2923, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16877. -/
noncomputable def v16877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2923 group7_2923_valid 2 ⟨7, 2923, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16878. -/
noncomputable def v16878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2923 group7_2923_valid 3 ⟨7, 2923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16879. -/
noncomputable def v16879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2923 group7_2923_valid 4 ⟨7, 2923, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16880. -/
noncomputable def v16880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2923 group7_2923_valid 5 ⟨7, 2923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16881. -/
noncomputable def v16881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2923 group7_2923_valid 6 ⟨7, 2923, 1, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16882. -/
noncomputable def v16882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2923 group7_2923_valid 7 ⟨7, 2923, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16883. -/
noncomputable def v16883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2923 group7_2923_valid 8 ⟨7, 2923, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16884. -/
noncomputable def v16884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2923 group7_2923_valid 9 ⟨7, 2923, 1, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16885. -/
noncomputable def v16885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2923 group7_2923_valid 10 ⟨7, 2923, 1, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16886. -/
noncomputable def v16886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2923 group7_2923_valid 11 ⟨7, 2923, 1, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16887. -/
noncomputable def v16887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2923 group7_2923_valid 12 ⟨7, 2923, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16888. -/
noncomputable def v16888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2923 group7_2923_valid 13 ⟨7, 2923, 3, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16889. -/
noncomputable def v16889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2923 group7_2923_valid 14 ⟨7, 2923, 3, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16890. -/
noncomputable def v16890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2923 group7_2923_valid 15 ⟨7, 2923, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16891. -/
noncomputable def v16891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2923 group7_2923_valid 16 ⟨7, 2923, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16892. -/
noncomputable def v16892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2923 group7_2923_valid 17 ⟨7, 2923, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16893. -/
noncomputable def v16893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2923 group7_2923_valid 18 ⟨7, 2923, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16894. -/
noncomputable def v16894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2923 group7_2923_valid 19 ⟨7, 2923, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16895. -/
noncomputable def v16895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2923 group7_2923_valid 20 ⟨7, 2923, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2924. -/
noncomputable def group7Mask2924 : List PatternKey := [⟨7, 2924, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2924, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2924, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2924, 2,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2924, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2924, 2, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 2924, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2924, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 2924, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2924, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 2924, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2924, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2924,
    5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2924, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2924, 5, 11, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2924, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2924_valid : ∀ k ∈ group7Mask2924, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2924 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16896. -/
noncomputable def v16896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2924 group7_2924_valid 0 ⟨7, 2924, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16897. -/
noncomputable def v16897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2924 group7_2924_valid 1 ⟨7, 2924, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16898. -/
noncomputable def v16898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2924 group7_2924_valid 2 ⟨7, 2924, 2, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16899. -/
noncomputable def v16899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2924 group7_2924_valid 3 ⟨7, 2924, 2, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16900. -/
noncomputable def v16900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2924 group7_2924_valid 4 ⟨7, 2924, 2, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16901. -/
noncomputable def v16901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2924 group7_2924_valid 5 ⟨7, 2924, 2, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16902. -/
noncomputable def v16902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2924 group7_2924_valid 6 ⟨7, 2924, 2, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16903. -/
noncomputable def v16903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2924 group7_2924_valid 7 ⟨7, 2924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16904. -/
noncomputable def v16904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2924 group7_2924_valid 8 ⟨7, 2924, 3, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16905. -/
noncomputable def v16905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2924 group7_2924_valid 9 ⟨7, 2924, 3, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16906. -/
noncomputable def v16906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2924 group7_2924_valid 10 ⟨7, 2924, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16907. -/
noncomputable def v16907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2924 group7_2924_valid 11 ⟨7, 2924, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16908. -/
noncomputable def v16908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2924 group7_2924_valid 12 ⟨7, 2924, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16909. -/
noncomputable def v16909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2924 group7_2924_valid 13 ⟨7, 2924, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16910. -/
noncomputable def v16910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2924 group7_2924_valid 14 ⟨7, 2924, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16911. -/
noncomputable def v16911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2924 group7_2924_valid 15 ⟨7, 2924, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2925. -/
noncomputable def group7Mask2925 : List PatternKey := [⟨7, 2925, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2925, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2925, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2925, 0,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2925, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2925, 2, 2, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2925, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2925, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2925, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2925, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 2925, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2925, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2925,
    3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2925, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2925, 3, 8, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2925, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2925, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2925, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2925, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 2925, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2925, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2925_valid : ∀ k ∈ group7Mask2925, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2925 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16912. -/
noncomputable def v16912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2925 group7_2925_valid 0 ⟨7, 2925, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16913. -/
noncomputable def v16913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2925 group7_2925_valid 1 ⟨7, 2925, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16914. -/
noncomputable def v16914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2925 group7_2925_valid 2 ⟨7, 2925, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16915. -/
noncomputable def v16915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2925 group7_2925_valid 3 ⟨7, 2925, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16916. -/
noncomputable def v16916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2925 group7_2925_valid 4 ⟨7, 2925, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16917. -/
noncomputable def v16917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2925 group7_2925_valid 5 ⟨7, 2925, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16918. -/
noncomputable def v16918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2925 group7_2925_valid 6 ⟨7, 2925, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16919. -/
noncomputable def v16919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2925 group7_2925_valid 7 ⟨7, 2925, 2, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16920. -/
noncomputable def v16920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2925 group7_2925_valid 8 ⟨7, 2925, 2, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16921. -/
noncomputable def v16921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2925 group7_2925_valid 9 ⟨7, 2925, 2, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16922. -/
noncomputable def v16922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2925 group7_2925_valid 10 ⟨7, 2925, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16923. -/
noncomputable def v16923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2925 group7_2925_valid 11 ⟨7, 2925, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16924. -/
noncomputable def v16924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2925 group7_2925_valid 12 ⟨7, 2925, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16925. -/
noncomputable def v16925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2925 group7_2925_valid 13 ⟨7, 2925, 3, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16926. -/
noncomputable def v16926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2925 group7_2925_valid 14 ⟨7, 2925, 3, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16927. -/
noncomputable def v16927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2925 group7_2925_valid 15 ⟨7, 2925, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16928. -/
noncomputable def v16928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2925 group7_2925_valid 16 ⟨7, 2925, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16929. -/
noncomputable def v16929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2925 group7_2925_valid 17 ⟨7, 2925, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16930. -/
noncomputable def v16930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2925 group7_2925_valid 18 ⟨7, 2925, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16931. -/
noncomputable def v16931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2925 group7_2925_valid 19 ⟨7, 2925, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16932. -/
noncomputable def v16932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2925 group7_2925_valid 20 ⟨7, 2925, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2926. -/
noncomputable def group7Mask2926 : List PatternKey := [⟨7, 2926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2926, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2926, 1,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2926, 1, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 2926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2926, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 2926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 2926, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2926, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2926,
    2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2926, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2926, 2, 11, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2926, 3, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 2926, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2926, 3, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 2926, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2926, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2926, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2926, 5,
    8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2926, 5, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2926, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2926, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2926, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2926, 6, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 2926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2926, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2926, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2926, 9,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2926_valid : ∀ k ∈ group7Mask2926, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2926 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16933. -/
noncomputable def v16933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 0 ⟨7, 2926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16934. -/
noncomputable def v16934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 1 ⟨7, 2926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16935. -/
noncomputable def v16935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 2 ⟨7, 2926, 1, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16936. -/
noncomputable def v16936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 3 ⟨7, 2926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16937. -/
noncomputable def v16937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 4 ⟨7, 2926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16938. -/
noncomputable def v16938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 5 ⟨7, 2926, 1, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16939. -/
noncomputable def v16939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 6 ⟨7, 2926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16940. -/
noncomputable def v16940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 7 ⟨7, 2926, 1, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16941. -/
noncomputable def v16941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 8 ⟨7, 2926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16942. -/
noncomputable def v16942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 9 ⟨7, 2926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16943. -/
noncomputable def v16943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 10 ⟨7, 2926, 2, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16944. -/
noncomputable def v16944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 11 ⟨7, 2926, 2, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16945. -/
noncomputable def v16945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 12 ⟨7, 2926, 2, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16946. -/
noncomputable def v16946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 13 ⟨7, 2926, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16947. -/
noncomputable def v16947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 14 ⟨7, 2926, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16948. -/
noncomputable def v16948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 15 ⟨7, 2926, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16949. -/
noncomputable def v16949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 16 ⟨7, 2926, 3, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16950. -/
noncomputable def v16950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 17 ⟨7, 2926, 3, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16951. -/
noncomputable def v16951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 18 ⟨7, 2926, 3, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16952. -/
noncomputable def v16952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 19 ⟨7, 2926, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16953. -/
noncomputable def v16953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 20 ⟨7, 2926, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16954. -/
noncomputable def v16954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 21 ⟨7, 2926, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16955. -/
noncomputable def v16955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 22 ⟨7, 2926, 5, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16956. -/
noncomputable def v16956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 23 ⟨7, 2926, 5, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16957. -/
noncomputable def v16957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 24 ⟨7, 2926, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16958. -/
noncomputable def v16958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 25 ⟨7, 2926, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16959. -/
noncomputable def v16959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 26 ⟨7, 2926, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16960. -/
noncomputable def v16960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 27 ⟨7, 2926, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16961. -/
noncomputable def v16961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 28 ⟨7, 2926, 6, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16962. -/
noncomputable def v16962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 29 ⟨7, 2926, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16963. -/
noncomputable def v16963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 30 ⟨7, 2926, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16964. -/
noncomputable def v16964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 31 ⟨7, 2926, 8, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16965. -/
noncomputable def v16965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 32 ⟨7, 2926, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16966. -/
noncomputable def v16966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 33 ⟨7, 2926, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16967. -/
noncomputable def v16967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 34 ⟨7, 2926, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16968. -/
noncomputable def v16968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2926 group7_2926_valid 35 ⟨7, 2926, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2927. -/
noncomputable def group7Mask2927 : List PatternKey := [⟨7, 2927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 0,
    3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 0, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 2927, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 2927, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 2927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927,
    1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 1, 8, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2927, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 2927, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927,
    2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 2, 11, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 3, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 2927, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 3, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 2927, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 5,
    8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 5, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2927, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 6, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 2927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2927, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 9,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2927_valid : ∀ k ∈ group7Mask2927, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2927 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 16969. -/
noncomputable def v16969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 0 ⟨7, 2927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16970. -/
noncomputable def v16970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 1 ⟨7, 2927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16971. -/
noncomputable def v16971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 2 ⟨7, 2927, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16972. -/
noncomputable def v16972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 3 ⟨7, 2927, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16973. -/
noncomputable def v16973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 4 ⟨7, 2927, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16974. -/
noncomputable def v16974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 5 ⟨7, 2927, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16975. -/
noncomputable def v16975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 6 ⟨7, 2927, 0, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16976. -/
noncomputable def v16976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 7 ⟨7, 2927, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16977. -/
noncomputable def v16977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 8 ⟨7, 2927, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16978. -/
noncomputable def v16978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 9 ⟨7, 2927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16979. -/
noncomputable def v16979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 10 ⟨7, 2927, 1, 2, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16980. -/
noncomputable def v16980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 11 ⟨7, 2927, 1, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16981. -/
noncomputable def v16981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 12 ⟨7, 2927, 1, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16982. -/
noncomputable def v16982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 13 ⟨7, 2927, 1, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16983. -/
noncomputable def v16983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 14 ⟨7, 2927, 1, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16984. -/
noncomputable def v16984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 15 ⟨7, 2927, 1, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16985. -/
noncomputable def v16985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 16 ⟨7, 2927, 1, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16986. -/
noncomputable def v16986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 17 ⟨7, 2927, 2, 2, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16987. -/
noncomputable def v16987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 18 ⟨7, 2927, 2, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16988. -/
noncomputable def v16988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 19 ⟨7, 2927, 2, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16989. -/
noncomputable def v16989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 20 ⟨7, 2927, 2, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16990. -/
noncomputable def v16990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 21 ⟨7, 2927, 2, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16991. -/
noncomputable def v16991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 22 ⟨7, 2927, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16992. -/
noncomputable def v16992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 23 ⟨7, 2927, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16993. -/
noncomputable def v16993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 24 ⟨7, 2927, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16994. -/
noncomputable def v16994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 25 ⟨7, 2927, 3, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16995. -/
noncomputable def v16995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 26 ⟨7, 2927, 3, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16996. -/
noncomputable def v16996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 27 ⟨7, 2927, 3, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16997. -/
noncomputable def v16997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 28 ⟨7, 2927, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16998. -/
noncomputable def v16998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 29 ⟨7, 2927, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 16999. -/
noncomputable def v16999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 30 ⟨7, 2927, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17000. -/
noncomputable def v17000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 31 ⟨7, 2927, 5, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17001. -/
noncomputable def v17001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 32 ⟨7, 2927, 5, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17002. -/
noncomputable def v17002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 33 ⟨7, 2927, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17003. -/
noncomputable def v17003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 34 ⟨7, 2927, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17004. -/
noncomputable def v17004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 35 ⟨7, 2927, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17005. -/
noncomputable def v17005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 36 ⟨7, 2927, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17006. -/
noncomputable def v17006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 37 ⟨7, 2927, 6, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17007. -/
noncomputable def v17007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 38 ⟨7, 2927, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17008. -/
noncomputable def v17008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 39 ⟨7, 2927, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17009. -/
noncomputable def v17009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 40 ⟨7, 2927, 8, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17010. -/
noncomputable def v17010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 41 ⟨7, 2927, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17011. -/
noncomputable def v17011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 42 ⟨7, 2927, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17012. -/
noncomputable def v17012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 43 ⟨7, 2927, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17013. -/
noncomputable def v17013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2927 group7_2927_valid 44 ⟨7, 2927, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2936. -/
noncomputable def group7Mask2936 : List PatternKey := [⟨7, 2936, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2936, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2936, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2936, 3,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2936, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2936, 3, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 2936, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2936, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 2936, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2936, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 2936, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2936, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2936,
    6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2936, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2936, 8, 8, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2936, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2936, 8, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 2936, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2936_valid : ∀ k ∈ group7Mask2936, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2936 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 17014. -/
noncomputable def v17014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2936 group7_2936_valid 0 ⟨7, 2936, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17015. -/
noncomputable def v17015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2936 group7_2936_valid 1 ⟨7, 2936, 3, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17016. -/
noncomputable def v17016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2936 group7_2936_valid 2 ⟨7, 2936, 3, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17017. -/
noncomputable def v17017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2936 group7_2936_valid 3 ⟨7, 2936, 3, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17018. -/
noncomputable def v17018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2936 group7_2936_valid 4 ⟨7, 2936, 3, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17019. -/
noncomputable def v17019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2936 group7_2936_valid 5 ⟨7, 2936, 3, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17020. -/
noncomputable def v17020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2936 group7_2936_valid 6 ⟨7, 2936, 3, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17021. -/
noncomputable def v17021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2936 group7_2936_valid 7 ⟨7, 2936, 5, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17022. -/
noncomputable def v17022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2936 group7_2936_valid 8 ⟨7, 2936, 5, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17023. -/
noncomputable def v17023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2936 group7_2936_valid 9 ⟨7, 2936, 5, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17024. -/
noncomputable def v17024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2936 group7_2936_valid 10 ⟨7, 2936, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17025. -/
noncomputable def v17025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2936 group7_2936_valid 11 ⟨7, 2936, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17026. -/
noncomputable def v17026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2936 group7_2936_valid 12 ⟨7, 2936, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17027. -/
noncomputable def v17027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2936 group7_2936_valid 13 ⟨7, 2936, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17028. -/
noncomputable def v17028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2936 group7_2936_valid 14 ⟨7, 2936, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17029. -/
noncomputable def v17029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2936 group7_2936_valid 15 ⟨7, 2936, 8, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17030. -/
noncomputable def v17030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2936 group7_2936_valid 16 ⟨7, 2936, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17031. -/
noncomputable def v17031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2936 group7_2936_valid 17 ⟨7, 2936, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2937. -/
noncomputable def group7Mask2937 : List PatternKey := [⟨7, 2937, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2937, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2937, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2937, 0,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2937, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2937, 0, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2937, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2937, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2937, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2937, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 2937, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2937, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2937,
    3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2937, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2937, 5, 6, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2937, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2937, 5, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 2937, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2937, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 2937, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2937, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2937, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2937, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2937, 11,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2937_valid : ∀ k ∈ group7Mask2937, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2937 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 17032. -/
noncomputable def v17032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2937 group7_2937_valid 0 ⟨7, 2937, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17033. -/
noncomputable def v17033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2937 group7_2937_valid 1 ⟨7, 2937, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17034. -/
noncomputable def v17034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2937 group7_2937_valid 2 ⟨7, 2937, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17035. -/
noncomputable def v17035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2937 group7_2937_valid 3 ⟨7, 2937, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17036. -/
noncomputable def v17036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2937 group7_2937_valid 4 ⟨7, 2937, 0, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17037. -/
noncomputable def v17037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2937 group7_2937_valid 5 ⟨7, 2937, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17038. -/
noncomputable def v17038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2937 group7_2937_valid 6 ⟨7, 2937, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17039. -/
noncomputable def v17039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2937 group7_2937_valid 7 ⟨7, 2937, 3, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17040. -/
noncomputable def v17040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2937 group7_2937_valid 8 ⟨7, 2937, 3, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17041. -/
noncomputable def v17041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2937 group7_2937_valid 9 ⟨7, 2937, 3, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17042. -/
noncomputable def v17042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2937 group7_2937_valid 10 ⟨7, 2937, 3, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17043. -/
noncomputable def v17043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2937 group7_2937_valid 11 ⟨7, 2937, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17044. -/
noncomputable def v17044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2937 group7_2937_valid 12 ⟨7, 2937, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17045. -/
noncomputable def v17045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2937 group7_2937_valid 13 ⟨7, 2937, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17046. -/
noncomputable def v17046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2937 group7_2937_valid 14 ⟨7, 2937, 5, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17047. -/
noncomputable def v17047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2937 group7_2937_valid 15 ⟨7, 2937, 5, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17048. -/
noncomputable def v17048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2937 group7_2937_valid 16 ⟨7, 2937, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17049. -/
noncomputable def v17049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2937 group7_2937_valid 17 ⟨7, 2937, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17050. -/
noncomputable def v17050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2937 group7_2937_valid 18 ⟨7, 2937, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17051. -/
noncomputable def v17051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2937 group7_2937_valid 19 ⟨7, 2937, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17052. -/
noncomputable def v17052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2937 group7_2937_valid 20 ⟨7, 2937, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17053. -/
noncomputable def v17053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2937 group7_2937_valid 21 ⟨7, 2937, 8, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17054. -/
noncomputable def v17054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2937 group7_2937_valid 22 ⟨7, 2937, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17055. -/
noncomputable def v17055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2937 group7_2937_valid 23 ⟨7, 2937, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2938. -/
noncomputable def group7Mask2938 : List PatternKey := [⟨7, 2938, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2938, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2938, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2938, 1,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2938, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2938, 1, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2938, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2938, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2938, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2938, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 2938, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2938, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2938,
    3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2938, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2938, 5, 6, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2938, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2938, 5, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 2938, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2938, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 2938, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2938, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2938, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2938, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2938, 11,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2938_valid : ∀ k ∈ group7Mask2938, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2938 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 17056. -/
noncomputable def v17056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2938 group7_2938_valid 0 ⟨7, 2938, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17057. -/
noncomputable def v17057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2938 group7_2938_valid 1 ⟨7, 2938, 1, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17058. -/
noncomputable def v17058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2938 group7_2938_valid 2 ⟨7, 2938, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17059. -/
noncomputable def v17059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2938 group7_2938_valid 3 ⟨7, 2938, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17060. -/
noncomputable def v17060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2938 group7_2938_valid 4 ⟨7, 2938, 1, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17061. -/
noncomputable def v17061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2938 group7_2938_valid 5 ⟨7, 2938, 1, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17062. -/
noncomputable def v17062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2938 group7_2938_valid 6 ⟨7, 2938, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17063. -/
noncomputable def v17063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2938 group7_2938_valid 7 ⟨7, 2938, 3, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17064. -/
noncomputable def v17064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2938 group7_2938_valid 8 ⟨7, 2938, 3, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17065. -/
noncomputable def v17065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2938 group7_2938_valid 9 ⟨7, 2938, 3, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17066. -/
noncomputable def v17066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2938 group7_2938_valid 10 ⟨7, 2938, 3, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17067. -/
noncomputable def v17067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2938 group7_2938_valid 11 ⟨7, 2938, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17068. -/
noncomputable def v17068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2938 group7_2938_valid 12 ⟨7, 2938, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17069. -/
noncomputable def v17069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2938 group7_2938_valid 13 ⟨7, 2938, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17070. -/
noncomputable def v17070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2938 group7_2938_valid 14 ⟨7, 2938, 5, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17071. -/
noncomputable def v17071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2938 group7_2938_valid 15 ⟨7, 2938, 5, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17072. -/
noncomputable def v17072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2938 group7_2938_valid 16 ⟨7, 2938, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17073. -/
noncomputable def v17073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2938 group7_2938_valid 17 ⟨7, 2938, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17074. -/
noncomputable def v17074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2938 group7_2938_valid 18 ⟨7, 2938, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17075. -/
noncomputable def v17075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2938 group7_2938_valid 19 ⟨7, 2938, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17076. -/
noncomputable def v17076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2938 group7_2938_valid 20 ⟨7, 2938, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17077. -/
noncomputable def v17077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2938 group7_2938_valid 21 ⟨7, 2938, 8, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17078. -/
noncomputable def v17078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2938 group7_2938_valid 22 ⟨7, 2938, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17079. -/
noncomputable def v17079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2938 group7_2938_valid 23 ⟨7, 2938, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2939. -/
noncomputable def group7Mask2939 : List PatternKey := [⟨7, 2939, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2939, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2939, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2939, 0,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2939, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2939, 0, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 2939, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2939, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 2939, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2939, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 2939, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2939, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2939,
    1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2939, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2939, 3, 4, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2939, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2939, 3, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 2939, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2939, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 2939, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2939, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2939, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2939, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2939, 5,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2939, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2939, 6, 8, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2939, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2939, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2939, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2939, 8, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 2939, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2939_valid : ∀ k ∈ group7Mask2939, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2939 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 17080. -/
noncomputable def v17080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2939 group7_2939_valid 0 ⟨7, 2939, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17081. -/
noncomputable def v17081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2939 group7_2939_valid 1 ⟨7, 2939, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17082. -/
noncomputable def v17082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2939 group7_2939_valid 2 ⟨7, 2939, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17083. -/
noncomputable def v17083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2939 group7_2939_valid 3 ⟨7, 2939, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17084. -/
noncomputable def v17084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2939 group7_2939_valid 4 ⟨7, 2939, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17085. -/
noncomputable def v17085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2939 group7_2939_valid 5 ⟨7, 2939, 0, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17086. -/
noncomputable def v17086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2939 group7_2939_valid 6 ⟨7, 2939, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17087. -/
noncomputable def v17087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2939 group7_2939_valid 7 ⟨7, 2939, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17088. -/
noncomputable def v17088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2939 group7_2939_valid 8 ⟨7, 2939, 1, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17089. -/
noncomputable def v17089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2939 group7_2939_valid 9 ⟨7, 2939, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17090. -/
noncomputable def v17090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2939 group7_2939_valid 10 ⟨7, 2939, 1, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17091. -/
noncomputable def v17091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2939 group7_2939_valid 11 ⟨7, 2939, 1, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17092. -/
noncomputable def v17092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2939 group7_2939_valid 12 ⟨7, 2939, 1, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17093. -/
noncomputable def v17093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2939 group7_2939_valid 13 ⟨7, 2939, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17094. -/
noncomputable def v17094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2939 group7_2939_valid 14 ⟨7, 2939, 3, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17095. -/
noncomputable def v17095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2939 group7_2939_valid 15 ⟨7, 2939, 3, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17096. -/
noncomputable def v17096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2939 group7_2939_valid 16 ⟨7, 2939, 3, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17097. -/
noncomputable def v17097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2939 group7_2939_valid 17 ⟨7, 2939, 3, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17098. -/
noncomputable def v17098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2939 group7_2939_valid 18 ⟨7, 2939, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17099. -/
noncomputable def v17099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2939 group7_2939_valid 19 ⟨7, 2939, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17100. -/
noncomputable def v17100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2939 group7_2939_valid 20 ⟨7, 2939, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17101. -/
noncomputable def v17101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2939 group7_2939_valid 21 ⟨7, 2939, 5, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17102. -/
noncomputable def v17102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2939 group7_2939_valid 22 ⟨7, 2939, 5, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17103. -/
noncomputable def v17103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2939 group7_2939_valid 23 ⟨7, 2939, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17104. -/
noncomputable def v17104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2939 group7_2939_valid 24 ⟨7, 2939, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17105. -/
noncomputable def v17105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2939 group7_2939_valid 25 ⟨7, 2939, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17106. -/
noncomputable def v17106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2939 group7_2939_valid 26 ⟨7, 2939, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17107. -/
noncomputable def v17107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2939 group7_2939_valid 27 ⟨7, 2939, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17108. -/
noncomputable def v17108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2939 group7_2939_valid 28 ⟨7, 2939, 8, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17109. -/
noncomputable def v17109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2939 group7_2939_valid 29 ⟨7, 2939, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17110. -/
noncomputable def v17110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2939 group7_2939_valid 30 ⟨7, 2939, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2940. -/
noncomputable def group7Mask2940 : List PatternKey := [⟨7, 2940, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2940, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2940, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2940, 2,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2940, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2940, 2, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2940, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2940, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2940, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2940, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 2940, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2940, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2940,
    3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2940, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2940, 5, 6, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2940, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2940, 5, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 2940, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2940, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 2940, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2940, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2940, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2940, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2940, 11,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2940_valid : ∀ k ∈ group7Mask2940, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2940 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 17111. -/
noncomputable def v17111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2940 group7_2940_valid 0 ⟨7, 2940, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17112. -/
noncomputable def v17112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2940 group7_2940_valid 1 ⟨7, 2940, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17113. -/
noncomputable def v17113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2940 group7_2940_valid 2 ⟨7, 2940, 2, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17114. -/
noncomputable def v17114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2940 group7_2940_valid 3 ⟨7, 2940, 2, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17115. -/
noncomputable def v17115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2940 group7_2940_valid 4 ⟨7, 2940, 2, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17116. -/
noncomputable def v17116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2940 group7_2940_valid 5 ⟨7, 2940, 2, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17117. -/
noncomputable def v17117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2940 group7_2940_valid 6 ⟨7, 2940, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17118. -/
noncomputable def v17118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2940 group7_2940_valid 7 ⟨7, 2940, 3, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17119. -/
noncomputable def v17119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2940 group7_2940_valid 8 ⟨7, 2940, 3, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17120. -/
noncomputable def v17120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2940 group7_2940_valid 9 ⟨7, 2940, 3, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17121. -/
noncomputable def v17121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2940 group7_2940_valid 10 ⟨7, 2940, 3, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17122. -/
noncomputable def v17122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2940 group7_2940_valid 11 ⟨7, 2940, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17123. -/
noncomputable def v17123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2940 group7_2940_valid 12 ⟨7, 2940, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17124. -/
noncomputable def v17124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2940 group7_2940_valid 13 ⟨7, 2940, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17125. -/
noncomputable def v17125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2940 group7_2940_valid 14 ⟨7, 2940, 5, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17126. -/
noncomputable def v17126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2940 group7_2940_valid 15 ⟨7, 2940, 5, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17127. -/
noncomputable def v17127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2940 group7_2940_valid 16 ⟨7, 2940, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17128. -/
noncomputable def v17128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2940 group7_2940_valid 17 ⟨7, 2940, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17129. -/
noncomputable def v17129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2940 group7_2940_valid 18 ⟨7, 2940, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17130. -/
noncomputable def v17130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2940 group7_2940_valid 19 ⟨7, 2940, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17131. -/
noncomputable def v17131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2940 group7_2940_valid 20 ⟨7, 2940, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17132. -/
noncomputable def v17132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2940 group7_2940_valid 21 ⟨7, 2940, 8, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17133. -/
noncomputable def v17133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2940 group7_2940_valid 22 ⟨7, 2940, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17134. -/
noncomputable def v17134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2940 group7_2940_valid 23 ⟨7, 2940, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2941. -/
noncomputable def group7Mask2941 : List PatternKey := [⟨7, 2941, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2941, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2941, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2941, 0,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2941, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2941, 0, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 2941, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2941, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 2941, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2941, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 2941, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2941, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2941,
    2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2941, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2941, 3, 4, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2941, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2941, 3, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 2941, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2941, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 2941, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2941, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2941, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2941, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2941, 5,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2941, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2941, 6, 8, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2941, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2941, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2941, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2941, 8, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 2941, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2941_valid : ∀ k ∈ group7Mask2941, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2941 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 17135. -/
noncomputable def v17135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2941 group7_2941_valid 0 ⟨7, 2941, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17136. -/
noncomputable def v17136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2941 group7_2941_valid 1 ⟨7, 2941, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17137. -/
noncomputable def v17137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2941 group7_2941_valid 2 ⟨7, 2941, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17138. -/
noncomputable def v17138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2941 group7_2941_valid 3 ⟨7, 2941, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17139. -/
noncomputable def v17139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2941 group7_2941_valid 4 ⟨7, 2941, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17140. -/
noncomputable def v17140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2941 group7_2941_valid 5 ⟨7, 2941, 0, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17141. -/
noncomputable def v17141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2941 group7_2941_valid 6 ⟨7, 2941, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17142. -/
noncomputable def v17142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2941 group7_2941_valid 7 ⟨7, 2941, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17143. -/
noncomputable def v17143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2941 group7_2941_valid 8 ⟨7, 2941, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17144. -/
noncomputable def v17144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2941 group7_2941_valid 9 ⟨7, 2941, 2, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17145. -/
noncomputable def v17145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2941 group7_2941_valid 10 ⟨7, 2941, 2, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17146. -/
noncomputable def v17146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2941 group7_2941_valid 11 ⟨7, 2941, 2, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17147. -/
noncomputable def v17147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2941 group7_2941_valid 12 ⟨7, 2941, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17148. -/
noncomputable def v17148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2941 group7_2941_valid 13 ⟨7, 2941, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17149. -/
noncomputable def v17149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2941 group7_2941_valid 14 ⟨7, 2941, 3, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17150. -/
noncomputable def v17150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2941 group7_2941_valid 15 ⟨7, 2941, 3, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17151. -/
noncomputable def v17151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2941 group7_2941_valid 16 ⟨7, 2941, 3, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17152. -/
noncomputable def v17152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2941 group7_2941_valid 17 ⟨7, 2941, 3, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17153. -/
noncomputable def v17153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2941 group7_2941_valid 18 ⟨7, 2941, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17154. -/
noncomputable def v17154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2941 group7_2941_valid 19 ⟨7, 2941, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17155. -/
noncomputable def v17155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2941 group7_2941_valid 20 ⟨7, 2941, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17156. -/
noncomputable def v17156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2941 group7_2941_valid 21 ⟨7, 2941, 5, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17157. -/
noncomputable def v17157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2941 group7_2941_valid 22 ⟨7, 2941, 5, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17158. -/
noncomputable def v17158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2941 group7_2941_valid 23 ⟨7, 2941, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17159. -/
noncomputable def v17159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2941 group7_2941_valid 24 ⟨7, 2941, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17160. -/
noncomputable def v17160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2941 group7_2941_valid 25 ⟨7, 2941, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17161. -/
noncomputable def v17161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2941 group7_2941_valid 26 ⟨7, 2941, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17162. -/
noncomputable def v17162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2941 group7_2941_valid 27 ⟨7, 2941, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17163. -/
noncomputable def v17163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2941 group7_2941_valid 28 ⟨7, 2941, 8, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17164. -/
noncomputable def v17164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2941 group7_2941_valid 29 ⟨7, 2941, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17165. -/
noncomputable def v17165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2941 group7_2941_valid 30 ⟨7, 2941, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2942. -/
noncomputable def group7Mask2942 : List PatternKey := [⟨7, 2942, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2942, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2942, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2942, 1,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2942, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2942, 1, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 2942, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2942, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 2942, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2942, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 2942, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2942, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2942,
    2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2942, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2942, 3, 4, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2942, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2942, 3, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 2942, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2942, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 2942, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2942, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2942, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2942, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2942, 5,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2942, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2942, 6, 8, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 2942, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2942, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 2942, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2942, 8, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 2942, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_2942_valid : ∀ k ∈ group7Mask2942, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2942 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 17166. -/
noncomputable def v17166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2942 group7_2942_valid 0 ⟨7, 2942, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17167. -/
noncomputable def v17167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2942 group7_2942_valid 1 ⟨7, 2942, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17168. -/
noncomputable def v17168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2942 group7_2942_valid 2 ⟨7, 2942, 1, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17169. -/
noncomputable def v17169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2942 group7_2942_valid 3 ⟨7, 2942, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17170. -/
noncomputable def v17170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2942 group7_2942_valid 4 ⟨7, 2942, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17171. -/
noncomputable def v17171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2942 group7_2942_valid 5 ⟨7, 2942, 1, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17172. -/
noncomputable def v17172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2942 group7_2942_valid 6 ⟨7, 2942, 1, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17173. -/
noncomputable def v17173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2942 group7_2942_valid 7 ⟨7, 2942, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17174. -/
noncomputable def v17174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2942 group7_2942_valid 8 ⟨7, 2942, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17175. -/
noncomputable def v17175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2942 group7_2942_valid 9 ⟨7, 2942, 2, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17176. -/
noncomputable def v17176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2942 group7_2942_valid 10 ⟨7, 2942, 2, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17177. -/
noncomputable def v17177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2942 group7_2942_valid 11 ⟨7, 2942, 2, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17178. -/
noncomputable def v17178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2942 group7_2942_valid 12 ⟨7, 2942, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17179. -/
noncomputable def v17179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2942 group7_2942_valid 13 ⟨7, 2942, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17180. -/
noncomputable def v17180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2942 group7_2942_valid 14 ⟨7, 2942, 3, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17181. -/
noncomputable def v17181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2942 group7_2942_valid 15 ⟨7, 2942, 3, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17182. -/
noncomputable def v17182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2942 group7_2942_valid 16 ⟨7, 2942, 3, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17183. -/
noncomputable def v17183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2942 group7_2942_valid 17 ⟨7, 2942, 3, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17184. -/
noncomputable def v17184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2942 group7_2942_valid 18 ⟨7, 2942, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17185. -/
noncomputable def v17185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2942 group7_2942_valid 19 ⟨7, 2942, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17186. -/
noncomputable def v17186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2942 group7_2942_valid 20 ⟨7, 2942, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17187. -/
noncomputable def v17187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2942 group7_2942_valid 21 ⟨7, 2942, 5, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17188. -/
noncomputable def v17188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2942 group7_2942_valid 22 ⟨7, 2942, 5, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17189. -/
noncomputable def v17189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2942 group7_2942_valid 23 ⟨7, 2942, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17190. -/
noncomputable def v17190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2942 group7_2942_valid 24 ⟨7, 2942, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17191. -/
noncomputable def v17191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2942 group7_2942_valid 25 ⟨7, 2942, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17192. -/
noncomputable def v17192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2942 group7_2942_valid 26 ⟨7, 2942, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17193. -/
noncomputable def v17193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2942 group7_2942_valid 27 ⟨7, 2942, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17194. -/
noncomputable def v17194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2942 group7_2942_valid 28 ⟨7, 2942, 8, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17195. -/
noncomputable def v17195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2942 group7_2942_valid 29 ⟨7, 2942, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17196. -/
noncomputable def v17196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2942 group7_2942_valid 30 ⟨7, 2942, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 2943. -/
noncomputable def group7Mask2943 : List PatternKey := [⟨7, 2943, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2943, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 0,
    3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 0, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 2943, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 2943, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 2943, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943,
    1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 1, 11, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 2, 3, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 2943, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 2, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 2943, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    2943, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 3,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 3, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 2943, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 2943, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 2943, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943,
    6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 6, 11, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 8, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 2943, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩]
theorem group7_2943_valid : ∀ k ∈ group7Mask2943, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (2943 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 17197. -/
noncomputable def v17197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 0 ⟨7, 2943, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17198. -/
noncomputable def v17198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 1 ⟨7, 2943, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17199. -/
noncomputable def v17199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 2 ⟨7, 2943, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17200. -/
noncomputable def v17200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 3 ⟨7, 2943, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17201. -/
noncomputable def v17201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 4 ⟨7, 2943, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17202. -/
noncomputable def v17202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 5 ⟨7, 2943, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17203. -/
noncomputable def v17203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 6 ⟨7, 2943, 0, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17204. -/
noncomputable def v17204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 7 ⟨7, 2943, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17205. -/
noncomputable def v17205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 8 ⟨7, 2943, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17206. -/
noncomputable def v17206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 9 ⟨7, 2943, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17207. -/
noncomputable def v17207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 10 ⟨7, 2943, 1, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17208. -/
noncomputable def v17208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 11 ⟨7, 2943, 1, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17209. -/
noncomputable def v17209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 12 ⟨7, 2943, 1, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17210. -/
noncomputable def v17210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 13 ⟨7, 2943, 1, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17211. -/
noncomputable def v17211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 14 ⟨7, 2943, 1, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17212. -/
noncomputable def v17212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 15 ⟨7, 2943, 2, 2, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17213. -/
noncomputable def v17213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 16 ⟨7, 2943, 2, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17214. -/
noncomputable def v17214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 17 ⟨7, 2943, 2, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17215. -/
noncomputable def v17215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 18 ⟨7, 2943, 2, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17216. -/
noncomputable def v17216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 19 ⟨7, 2943, 2, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17217. -/
noncomputable def v17217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 20 ⟨7, 2943, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17218. -/
noncomputable def v17218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 21 ⟨7, 2943, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17219. -/
noncomputable def v17219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 22 ⟨7, 2943, 3, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17220. -/
noncomputable def v17220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 23 ⟨7, 2943, 3, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17221. -/
noncomputable def v17221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 24 ⟨7, 2943, 3, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17222. -/
noncomputable def v17222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 25 ⟨7, 2943, 3, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17223. -/
noncomputable def v17223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 26 ⟨7, 2943, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17224. -/
noncomputable def v17224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 27 ⟨7, 2943, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17225. -/
noncomputable def v17225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 28 ⟨7, 2943, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17226. -/
noncomputable def v17226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 29 ⟨7, 2943, 5, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17227. -/
noncomputable def v17227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 30 ⟨7, 2943, 5, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17228. -/
noncomputable def v17228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 31 ⟨7, 2943, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17229. -/
noncomputable def v17229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 32 ⟨7, 2943, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17230. -/
noncomputable def v17230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 33 ⟨7, 2943, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17231. -/
noncomputable def v17231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 34 ⟨7, 2943, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17232. -/
noncomputable def v17232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 35 ⟨7, 2943, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17233. -/
noncomputable def v17233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 36 ⟨7, 2943, 8, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17234. -/
noncomputable def v17234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 37 ⟨7, 2943, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17235. -/
noncomputable def v17235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask2943 group7_2943_valid 38 ⟨7, 2943, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 3054. -/
noncomputable def group7Mask3054 : List PatternKey := [⟨7, 3054, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    3054, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3054, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3054, 1,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3054, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3054, 1, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 3054, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3054, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 3054, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3054, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 3054, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3054, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3054,
    3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3054, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3054, 5, 5, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3054, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3054, 5, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 3054, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_3054_valid : ∀ k ∈ group7Mask3054, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (3054 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 17236. -/
noncomputable def v17236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3054 group7_3054_valid 0 ⟨7, 3054, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17237. -/
noncomputable def v17237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3054 group7_3054_valid 1 ⟨7, 3054, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17238. -/
noncomputable def v17238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3054 group7_3054_valid 2 ⟨7, 3054, 1, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17239. -/
noncomputable def v17239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3054 group7_3054_valid 3 ⟨7, 3054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17240. -/
noncomputable def v17240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3054 group7_3054_valid 4 ⟨7, 3054, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17241. -/
noncomputable def v17241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3054 group7_3054_valid 5 ⟨7, 3054, 1, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17242. -/
noncomputable def v17242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3054 group7_3054_valid 6 ⟨7, 3054, 1, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17243. -/
noncomputable def v17243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3054 group7_3054_valid 7 ⟨7, 3054, 1, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17244. -/
noncomputable def v17244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3054 group7_3054_valid 8 ⟨7, 3054, 1, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17245. -/
noncomputable def v17245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3054 group7_3054_valid 9 ⟨7, 3054, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17246. -/
noncomputable def v17246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3054 group7_3054_valid 10 ⟨7, 3054, 3, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17247. -/
noncomputable def v17247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3054 group7_3054_valid 11 ⟨7, 3054, 3, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17248. -/
noncomputable def v17248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3054 group7_3054_valid 12 ⟨7, 3054, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17249. -/
noncomputable def v17249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3054 group7_3054_valid 13 ⟨7, 3054, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17250. -/
noncomputable def v17250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3054 group7_3054_valid 14 ⟨7, 3054, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17251. -/
noncomputable def v17251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3054 group7_3054_valid 15 ⟨7, 3054, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17252. -/
noncomputable def v17252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3054 group7_3054_valid 16 ⟨7, 3054, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17253. -/
noncomputable def v17253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3054 group7_3054_valid 17 ⟨7, 3054, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 3055. -/
noncomputable def group7Mask3055 : List PatternKey := [⟨7, 3055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    3055, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3055, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3055, 0,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3055, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3055, 1, 1, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 3055, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3055, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 3055, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3055, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 3055, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3055, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3055,
    1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3055, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3055, 3, 3, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3055, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3055, 3, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 3055, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3055, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 3055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3055, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    3055, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3055, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_3055_valid : ∀ k ∈ group7Mask3055, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (3055 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 17254. -/
noncomputable def v17254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3055 group7_3055_valid 0 ⟨7, 3055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17255. -/
noncomputable def v17255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3055 group7_3055_valid 1 ⟨7, 3055, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17256. -/
noncomputable def v17256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3055 group7_3055_valid 2 ⟨7, 3055, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17257. -/
noncomputable def v17257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3055 group7_3055_valid 3 ⟨7, 3055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17258. -/
noncomputable def v17258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3055 group7_3055_valid 4 ⟨7, 3055, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17259. -/
noncomputable def v17259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3055 group7_3055_valid 5 ⟨7, 3055, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17260. -/
noncomputable def v17260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3055 group7_3055_valid 6 ⟨7, 3055, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17261. -/
noncomputable def v17261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3055 group7_3055_valid 7 ⟨7, 3055, 1, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17262. -/
noncomputable def v17262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3055 group7_3055_valid 8 ⟨7, 3055, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17263. -/
noncomputable def v17263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3055 group7_3055_valid 9 ⟨7, 3055, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17264. -/
noncomputable def v17264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3055 group7_3055_valid 10 ⟨7, 3055, 1, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17265. -/
noncomputable def v17265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3055 group7_3055_valid 11 ⟨7, 3055, 1, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17266. -/
noncomputable def v17266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3055 group7_3055_valid 12 ⟨7, 3055, 1, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17267. -/
noncomputable def v17267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3055 group7_3055_valid 13 ⟨7, 3055, 1, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17268. -/
noncomputable def v17268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3055 group7_3055_valid 14 ⟨7, 3055, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17269. -/
noncomputable def v17269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3055 group7_3055_valid 15 ⟨7, 3055, 3, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17270. -/
noncomputable def v17270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3055 group7_3055_valid 16 ⟨7, 3055, 3, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17271. -/
noncomputable def v17271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3055 group7_3055_valid 17 ⟨7, 3055, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17272. -/
noncomputable def v17272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3055 group7_3055_valid 18 ⟨7, 3055, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17273. -/
noncomputable def v17273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3055 group7_3055_valid 19 ⟨7, 3055, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17274. -/
noncomputable def v17274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3055 group7_3055_valid 20 ⟨7, 3055, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17275. -/
noncomputable def v17275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3055 group7_3055_valid 21 ⟨7, 3055, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17276. -/
noncomputable def v17276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3055 group7_3055_valid 22 ⟨7, 3055, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 3064. -/
noncomputable def group7Mask3064 : List PatternKey := [⟨7, 3064, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    3064, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3064, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3064, 3,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3064, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3064, 3, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 3064, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3064, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 3064, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3064, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 3064, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3064, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3064,
    6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3064, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3064, 6, 11, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3064, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3064, 8, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 3064, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3064, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩]
theorem group7_3064_valid : ∀ k ∈ group7Mask3064, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (3064 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 17277. -/
noncomputable def v17277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3064 group7_3064_valid 0 ⟨7, 3064, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17278. -/
noncomputable def v17278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3064 group7_3064_valid 1 ⟨7, 3064, 3, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17279. -/
noncomputable def v17279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3064 group7_3064_valid 2 ⟨7, 3064, 3, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17280. -/
noncomputable def v17280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3064 group7_3064_valid 3 ⟨7, 3064, 3, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17281. -/
noncomputable def v17281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3064 group7_3064_valid 4 ⟨7, 3064, 3, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17282. -/
noncomputable def v17282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3064 group7_3064_valid 5 ⟨7, 3064, 3, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17283. -/
noncomputable def v17283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3064 group7_3064_valid 6 ⟨7, 3064, 3, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17284. -/
noncomputable def v17284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3064 group7_3064_valid 7 ⟨7, 3064, 5, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17285. -/
noncomputable def v17285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3064 group7_3064_valid 8 ⟨7, 3064, 5, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17286. -/
noncomputable def v17286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3064 group7_3064_valid 9 ⟨7, 3064, 5, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17287. -/
noncomputable def v17287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3064 group7_3064_valid 10 ⟨7, 3064, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17288. -/
noncomputable def v17288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3064 group7_3064_valid 11 ⟨7, 3064, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17289. -/
noncomputable def v17289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3064 group7_3064_valid 12 ⟨7, 3064, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17290. -/
noncomputable def v17290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3064 group7_3064_valid 13 ⟨7, 3064, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17291. -/
noncomputable def v17291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3064 group7_3064_valid 14 ⟨7, 3064, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17292. -/
noncomputable def v17292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3064 group7_3064_valid 15 ⟨7, 3064, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17293. -/
noncomputable def v17293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3064 group7_3064_valid 16 ⟨7, 3064, 8, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17294. -/
noncomputable def v17294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3064 group7_3064_valid 17 ⟨7, 3064, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 17295. -/
noncomputable def v17295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask3064 group7_3064_valid 18 ⟨7, 3064, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
end EN.Certificate.SharedKeys
