/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part130

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The canonical keys on 7 active vertices and adjacency mask 454654. -/
noncomputable def group7Mask454654 : List PatternKey := [⟨7, 454654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 454654, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454654, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454654, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454654, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454654, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454654, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454654, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454654, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454654, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454654, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454654, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454654, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454654, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 3, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454654, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454654, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454654, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454654, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454654, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454654, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454654, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454654, 13, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 13, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454654, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 14, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454654, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_454654_valid : ∀ k ∈ group7Mask454654, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (454654 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 47505. -/
noncomputable def v47505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 0 ⟨7, 454654, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47506. -/
noncomputable def v47506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 1 ⟨7, 454654, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47507. -/
noncomputable def v47507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 2 ⟨7, 454654, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47508. -/
noncomputable def v47508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 3 ⟨7, 454654, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47509. -/
noncomputable def v47509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 4 ⟨7, 454654, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47510. -/
noncomputable def v47510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 5 ⟨7, 454654, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47511. -/
noncomputable def v47511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 6 ⟨7, 454654, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47512. -/
noncomputable def v47512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 7 ⟨7, 454654, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47513. -/
noncomputable def v47513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 8 ⟨7, 454654, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47514. -/
noncomputable def v47514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 9 ⟨7, 454654, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47515. -/
noncomputable def v47515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 10 ⟨7, 454654, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47516. -/
noncomputable def v47516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 11 ⟨7, 454654, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47517. -/
noncomputable def v47517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 12 ⟨7, 454654, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47518. -/
noncomputable def v47518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 13 ⟨7, 454654, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47519. -/
noncomputable def v47519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 14 ⟨7, 454654, 1, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47520. -/
noncomputable def v47520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 15 ⟨7, 454654, 1, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47521. -/
noncomputable def v47521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 16 ⟨7, 454654, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47522. -/
noncomputable def v47522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 17 ⟨7, 454654, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47523. -/
noncomputable def v47523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 18 ⟨7, 454654, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47524. -/
noncomputable def v47524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 19 ⟨7, 454654, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47525. -/
noncomputable def v47525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 20 ⟨7, 454654, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47526. -/
noncomputable def v47526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 21 ⟨7, 454654, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47527. -/
noncomputable def v47527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 22 ⟨7, 454654, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47528. -/
noncomputable def v47528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 23 ⟨7, 454654, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47529. -/
noncomputable def v47529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 24 ⟨7, 454654, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47530. -/
noncomputable def v47530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 25 ⟨7, 454654, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47531. -/
noncomputable def v47531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 26 ⟨7, 454654, 3, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47532. -/
noncomputable def v47532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 27 ⟨7, 454654, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47533. -/
noncomputable def v47533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 28 ⟨7, 454654, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47534. -/
noncomputable def v47534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 29 ⟨7, 454654, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47535. -/
noncomputable def v47535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 30 ⟨7, 454654, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47536. -/
noncomputable def v47536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 31 ⟨7, 454654, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47537. -/
noncomputable def v47537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 32 ⟨7, 454654, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47538. -/
noncomputable def v47538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 33 ⟨7, 454654, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47539. -/
noncomputable def v47539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 34 ⟨7, 454654, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47540. -/
noncomputable def v47540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 35 ⟨7, 454654, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47541. -/
noncomputable def v47541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 36 ⟨7, 454654, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47542. -/
noncomputable def v47542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 37 ⟨7, 454654, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47543. -/
noncomputable def v47543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 38 ⟨7, 454654, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47544. -/
noncomputable def v47544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 39 ⟨7, 454654, 13, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47545. -/
noncomputable def v47545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 40 ⟨7, 454654, 13, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47546. -/
noncomputable def v47546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 41 ⟨7, 454654, 13, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47547. -/
noncomputable def v47547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 42 ⟨7, 454654, 13, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47548. -/
noncomputable def v47548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 43 ⟨7, 454654, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47549. -/
noncomputable def v47549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 44 ⟨7, 454654, 14, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47550. -/
noncomputable def v47550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 45 ⟨7, 454654, 14, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47551. -/
noncomputable def v47551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454654 group7_454654_valid 46 ⟨7, 454654, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 454655. -/
noncomputable def group7Mask454655 : List PatternKey := [⟨7, 454655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 454655, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454655, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454655, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454655, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454655, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454655, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454655, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454655, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454655, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454655, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454655, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454655, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454655, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454655, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454655, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454655, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454655, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 3, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454655, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454655, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454655, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454655, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454655, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454655, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454655, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454655, 13, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 13, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454655, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 14, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    454655, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_454655_valid : ∀ k ∈ group7Mask454655, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (454655 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 47552. -/
noncomputable def v47552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 0 ⟨7, 454655, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47553. -/
noncomputable def v47553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 1 ⟨7, 454655, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47554. -/
noncomputable def v47554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 2 ⟨7, 454655, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47555. -/
noncomputable def v47555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 3 ⟨7, 454655, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47556. -/
noncomputable def v47556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 4 ⟨7, 454655, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47557. -/
noncomputable def v47557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 5 ⟨7, 454655, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47558. -/
noncomputable def v47558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 6 ⟨7, 454655, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47559. -/
noncomputable def v47559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 7 ⟨7, 454655, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47560. -/
noncomputable def v47560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 8 ⟨7, 454655, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47561. -/
noncomputable def v47561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 9 ⟨7, 454655, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47562. -/
noncomputable def v47562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 10 ⟨7, 454655, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47563. -/
noncomputable def v47563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 11 ⟨7, 454655, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47564. -/
noncomputable def v47564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 12 ⟨7, 454655, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47565. -/
noncomputable def v47565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 13 ⟨7, 454655, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47566. -/
noncomputable def v47566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 14 ⟨7, 454655, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47567. -/
noncomputable def v47567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 15 ⟨7, 454655, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47568. -/
noncomputable def v47568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 16 ⟨7, 454655, 1, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47569. -/
noncomputable def v47569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 17 ⟨7, 454655, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47570. -/
noncomputable def v47570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 18 ⟨7, 454655, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47571. -/
noncomputable def v47571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 19 ⟨7, 454655, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47572. -/
noncomputable def v47572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 20 ⟨7, 454655, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47573. -/
noncomputable def v47573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 21 ⟨7, 454655, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47574. -/
noncomputable def v47574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 22 ⟨7, 454655, 1, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47575. -/
noncomputable def v47575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 23 ⟨7, 454655, 1, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47576. -/
noncomputable def v47576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 24 ⟨7, 454655, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47577. -/
noncomputable def v47577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 25 ⟨7, 454655, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47578. -/
noncomputable def v47578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 26 ⟨7, 454655, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47579. -/
noncomputable def v47579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 27 ⟨7, 454655, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47580. -/
noncomputable def v47580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 28 ⟨7, 454655, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47581. -/
noncomputable def v47581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 29 ⟨7, 454655, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47582. -/
noncomputable def v47582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 30 ⟨7, 454655, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47583. -/
noncomputable def v47583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 31 ⟨7, 454655, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47584. -/
noncomputable def v47584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 32 ⟨7, 454655, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47585. -/
noncomputable def v47585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 33 ⟨7, 454655, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47586. -/
noncomputable def v47586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 34 ⟨7, 454655, 3, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47587. -/
noncomputable def v47587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 35 ⟨7, 454655, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47588. -/
noncomputable def v47588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 36 ⟨7, 454655, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47589. -/
noncomputable def v47589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 37 ⟨7, 454655, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47590. -/
noncomputable def v47590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 38 ⟨7, 454655, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47591. -/
noncomputable def v47591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 39 ⟨7, 454655, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47592. -/
noncomputable def v47592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 40 ⟨7, 454655, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47593. -/
noncomputable def v47593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 41 ⟨7, 454655, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47594. -/
noncomputable def v47594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 42 ⟨7, 454655, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47595. -/
noncomputable def v47595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 43 ⟨7, 454655, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47596. -/
noncomputable def v47596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 44 ⟨7, 454655, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47597. -/
noncomputable def v47597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 45 ⟨7, 454655, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47598. -/
noncomputable def v47598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 46 ⟨7, 454655, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47599. -/
noncomputable def v47599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 47 ⟨7, 454655, 13, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47600. -/
noncomputable def v47600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 48 ⟨7, 454655, 13, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47601. -/
noncomputable def v47601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 49 ⟨7, 454655, 13, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47602. -/
noncomputable def v47602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 50 ⟨7, 454655, 13, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47603. -/
noncomputable def v47603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 51 ⟨7, 454655, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47604. -/
noncomputable def v47604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 52 ⟨7, 454655, 14, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47605. -/
noncomputable def v47605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 53 ⟨7, 454655, 14, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47606. -/
noncomputable def v47606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask454655 group7_454655_valid 54 ⟨7, 454655, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 458685. -/
noncomputable def group7Mask458685 : List PatternKey := [⟨7, 458685, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 458685, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458685, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458685, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 0, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458685, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458685, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458685, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458685, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458685, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458685, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458685, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458685, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458685, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458685, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458685, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458685, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458685, 4, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458685, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458685, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458685, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 11, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458685, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458685, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458685, 13, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 13, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458685, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 15, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458685, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_458685_valid : ∀ k ∈ group7Mask458685, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (458685 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 47607. -/
noncomputable def v47607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 0 ⟨7, 458685, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47608. -/
noncomputable def v47608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 1 ⟨7, 458685, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47609. -/
noncomputable def v47609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 2 ⟨7, 458685, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47610. -/
noncomputable def v47610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 3 ⟨7, 458685, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47611. -/
noncomputable def v47611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 4 ⟨7, 458685, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47612. -/
noncomputable def v47612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 5 ⟨7, 458685, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47613. -/
noncomputable def v47613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 6 ⟨7, 458685, 0, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47614. -/
noncomputable def v47614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 7 ⟨7, 458685, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47615. -/
noncomputable def v47615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 8 ⟨7, 458685, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47616. -/
noncomputable def v47616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 9 ⟨7, 458685, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47617. -/
noncomputable def v47617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 10 ⟨7, 458685, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47618. -/
noncomputable def v47618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 11 ⟨7, 458685, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47619. -/
noncomputable def v47619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 12 ⟨7, 458685, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47620. -/
noncomputable def v47620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 13 ⟨7, 458685, 2, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47621. -/
noncomputable def v47621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 14 ⟨7, 458685, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47622. -/
noncomputable def v47622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 15 ⟨7, 458685, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47623. -/
noncomputable def v47623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 16 ⟨7, 458685, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47624. -/
noncomputable def v47624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 17 ⟨7, 458685, 2, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47625. -/
noncomputable def v47625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 18 ⟨7, 458685, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47626. -/
noncomputable def v47626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 19 ⟨7, 458685, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47627. -/
noncomputable def v47627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 20 ⟨7, 458685, 2, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47628. -/
noncomputable def v47628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 21 ⟨7, 458685, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47629. -/
noncomputable def v47629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 22 ⟨7, 458685, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47630. -/
noncomputable def v47630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 23 ⟨7, 458685, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47631. -/
noncomputable def v47631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 24 ⟨7, 458685, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47632. -/
noncomputable def v47632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 25 ⟨7, 458685, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47633. -/
noncomputable def v47633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 26 ⟨7, 458685, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47634. -/
noncomputable def v47634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 27 ⟨7, 458685, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47635. -/
noncomputable def v47635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 28 ⟨7, 458685, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47636. -/
noncomputable def v47636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 29 ⟨7, 458685, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47637. -/
noncomputable def v47637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 30 ⟨7, 458685, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47638. -/
noncomputable def v47638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 31 ⟨7, 458685, 4, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47639. -/
noncomputable def v47639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 32 ⟨7, 458685, 4, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47640. -/
noncomputable def v47640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 33 ⟨7, 458685, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47641. -/
noncomputable def v47641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 34 ⟨7, 458685, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47642. -/
noncomputable def v47642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 35 ⟨7, 458685, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47643. -/
noncomputable def v47643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 36 ⟨7, 458685, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47644. -/
noncomputable def v47644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 37 ⟨7, 458685, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47645. -/
noncomputable def v47645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 38 ⟨7, 458685, 11, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47646. -/
noncomputable def v47646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 39 ⟨7, 458685, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47647. -/
noncomputable def v47647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 40 ⟨7, 458685, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47648. -/
noncomputable def v47648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 41 ⟨7, 458685, 13, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47649. -/
noncomputable def v47649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 42 ⟨7, 458685, 13, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47650. -/
noncomputable def v47650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 43 ⟨7, 458685, 13, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47651. -/
noncomputable def v47651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 44 ⟨7, 458685, 13, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47652. -/
noncomputable def v47652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 45 ⟨7, 458685, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47653. -/
noncomputable def v47653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 46 ⟨7, 458685, 15, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47654. -/
noncomputable def v47654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 47 ⟨7, 458685, 17, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47655. -/
noncomputable def v47655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458685 group7_458685_valid 48 ⟨7, 458685, 17, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
end EN.Certificate.SharedKeys
