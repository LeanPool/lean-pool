/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The verified pattern and serialization equality for canonical key entry 07474. -/
noncomputable def v07474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 0 ⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07475. -/
noncomputable def v07475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 1 ⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07476. -/
noncomputable def v07476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 2 ⟨6, 955, 0, 0, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07477. -/
noncomputable def v07477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 3 ⟨6, 955, 0, 0, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07478. -/
noncomputable def v07478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 4 ⟨6, 955, 0, 0, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07479. -/
noncomputable def v07479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 5 ⟨6, 955, 0, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07480. -/
noncomputable def v07480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 6 ⟨6, 955, 0, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07481. -/
noncomputable def v07481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 7 ⟨6, 955, 0, 1, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07482. -/
noncomputable def v07482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 8 ⟨6, 955, 0, 1, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07483. -/
noncomputable def v07483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 9 ⟨6, 955, 0, 1, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07484. -/
noncomputable def v07484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 10 ⟨6, 955, 0, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07485. -/
noncomputable def v07485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 11 ⟨6, 955, 0, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07486. -/
noncomputable def v07486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 12 ⟨6, 955, 0, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07487. -/
noncomputable def v07487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 13 ⟨6, 955, 0, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07488. -/
noncomputable def v07488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 14 ⟨6, 955, 0, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07489. -/
noncomputable def v07489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 15 ⟨6, 955, 0, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07490. -/
noncomputable def v07490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 16 ⟨6, 955, 0, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07491. -/
noncomputable def v07491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 17 ⟨6, 955, 0, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07492. -/
noncomputable def v07492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 18 ⟨6, 955, 0, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07493. -/
noncomputable def v07493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 19 ⟨6, 955, 0, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07494. -/
noncomputable def v07494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 20 ⟨6, 955, 0, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07495. -/
noncomputable def v07495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 21 ⟨6, 955, 0, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07496. -/
noncomputable def v07496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 22 ⟨6, 955, 0, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07497. -/
noncomputable def v07497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 23 ⟨6, 955, 1, 1, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07498. -/
noncomputable def v07498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 24 ⟨6, 955, 1, 1, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07499. -/
noncomputable def v07499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 25 ⟨6, 955, 1, 1, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07500. -/
noncomputable def v07500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 26 ⟨6, 955, 1, 1, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07501. -/
noncomputable def v07501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 27 ⟨6, 955, 1, 1, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07502. -/
noncomputable def v07502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 28 ⟨6, 955, 1, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07503. -/
noncomputable def v07503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 29 ⟨6, 955, 1, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07504. -/
noncomputable def v07504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 30 ⟨6, 955, 1, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07505. -/
noncomputable def v07505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 31 ⟨6, 955, 1, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07506. -/
noncomputable def v07506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 32 ⟨6, 955, 1, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07507. -/
noncomputable def v07507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 33 ⟨6, 955, 1, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07508. -/
noncomputable def v07508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 34 ⟨6, 955, 1, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07509. -/
noncomputable def v07509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 35 ⟨6, 955, 1, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07510. -/
noncomputable def v07510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 36 ⟨6, 955, 1, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07511. -/
noncomputable def v07511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 37 ⟨6, 955, 1, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07512. -/
noncomputable def v07512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 38 ⟨6, 955, 1, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07513. -/
noncomputable def v07513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 39 ⟨6, 955, 1, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07514. -/
noncomputable def v07514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 40 ⟨6, 955, 1, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07515. -/
noncomputable def v07515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 41 ⟨6, 955, 1, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07516. -/
noncomputable def v07516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 42 ⟨6, 955, 1, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07517. -/
noncomputable def v07517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 43 ⟨6, 955, 1, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07518. -/
noncomputable def v07518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 44 ⟨6, 955, 1, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07519. -/
noncomputable def v07519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 45 ⟨6, 955, 1, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07520. -/
noncomputable def v07520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 46 ⟨6, 955, 1, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07521. -/
noncomputable def v07521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 47 ⟨6, 955, 1, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07522. -/
noncomputable def v07522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 48 ⟨6, 955, 1, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07523. -/
noncomputable def v07523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 49 ⟨6, 955, 1, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07524. -/
noncomputable def v07524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 50 ⟨6, 955, 1, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07525. -/
noncomputable def v07525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 51 ⟨6, 955, 1, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07526. -/
noncomputable def v07526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 52 ⟨6, 955, 1, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07527. -/
noncomputable def v07527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 53 ⟨6, 955, 1, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07528. -/
noncomputable def v07528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 54 ⟨6, 955, 3, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07529. -/
noncomputable def v07529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 55 ⟨6, 955, 3, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07530. -/
noncomputable def v07530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 56 ⟨6, 955, 3, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07531. -/
noncomputable def v07531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 57 ⟨6, 955, 3, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07532. -/
noncomputable def v07532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 58 ⟨6, 955, 3, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07533. -/
noncomputable def v07533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 59 ⟨6, 955, 3, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07534. -/
noncomputable def v07534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 60 ⟨6, 955, 3, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07535. -/
noncomputable def v07535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 61 ⟨6, 955, 3, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07536. -/
noncomputable def v07536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 62 ⟨6, 955, 3, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07537. -/
noncomputable def v07537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 63 ⟨6, 955, 3, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07538. -/
noncomputable def v07538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 64 ⟨6, 955, 3, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07539. -/
noncomputable def v07539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 65 ⟨6, 955, 3, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07540. -/
noncomputable def v07540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 66 ⟨6, 955, 3, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07541. -/
noncomputable def v07541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 67 ⟨6, 955, 3, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07542. -/
noncomputable def v07542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 68 ⟨6, 955, 3, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07543. -/
noncomputable def v07543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 69 ⟨6, 955, 3, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07544. -/
noncomputable def v07544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 70 ⟨6, 955, 3, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07545. -/
noncomputable def v07545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 71 ⟨6, 955, 3, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07546. -/
noncomputable def v07546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 72 ⟨6, 955, 3, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07547. -/
noncomputable def v07547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 73 ⟨6, 955, 3, 8, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07548. -/
noncomputable def v07548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 74 ⟨6, 955, 3, 8, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07549. -/
noncomputable def v07549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 75 ⟨6, 955, 3, 8, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07550. -/
noncomputable def v07550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 76 ⟨6, 955, 3, 8, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07551. -/
noncomputable def v07551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 77 ⟨6, 955, 3, 8, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07552. -/
noncomputable def v07552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 78 ⟨6, 955, 3, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07553. -/
noncomputable def v07553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 79 ⟨6, 955, 3, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07554. -/
noncomputable def v07554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 80 ⟨6, 955, 3, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07555. -/
noncomputable def v07555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 81 ⟨6, 955, 3, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07556. -/
noncomputable def v07556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 82 ⟨6, 955, 3, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07557. -/
noncomputable def v07557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 83 ⟨6, 955, 3, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07558. -/
noncomputable def v07558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 84 ⟨6, 955, 3, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07559. -/
noncomputable def v07559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 85 ⟨6, 955, 9, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07560. -/
noncomputable def v07560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 86 ⟨6, 955, 9, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07561. -/
noncomputable def v07561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 87 ⟨6, 955, 9, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07562. -/
noncomputable def v07562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 88 ⟨6, 955, 9, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07563. -/
noncomputable def v07563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys955
    EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid 89 ⟨6, 955, 9, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07564. -/
noncomputable def v07564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 0 ⟨6, 956, 2, 2, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07565. -/
noncomputable def v07565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 1 ⟨6, 956, 2, 2, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07566. -/
noncomputable def v07566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 2 ⟨6, 956, 2, 2, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07567. -/
noncomputable def v07567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 3 ⟨6, 956, 2, 2, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07568. -/
noncomputable def v07568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 4 ⟨6, 956, 2, 2, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07569. -/
noncomputable def v07569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 5 ⟨6, 956, 2, 2, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07570. -/
noncomputable def v07570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 6 ⟨6, 956, 2, 3, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07571. -/
noncomputable def v07571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 7 ⟨6, 956, 2, 3, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07572. -/
noncomputable def v07572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 8 ⟨6, 956, 2, 3, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07573. -/
noncomputable def v07573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 9 ⟨6, 956, 2, 3, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07574. -/
noncomputable def v07574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 10 ⟨6, 956, 2, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07575. -/
noncomputable def v07575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 11 ⟨6, 956, 2, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07576. -/
noncomputable def v07576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 12 ⟨6, 956, 2, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07577. -/
noncomputable def v07577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 13 ⟨6, 956, 2, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07578. -/
noncomputable def v07578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 14 ⟨6, 956, 2, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07579. -/
noncomputable def v07579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 15 ⟨6, 956, 2, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07580. -/
noncomputable def v07580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 16 ⟨6, 956, 2, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07581. -/
noncomputable def v07581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 17 ⟨6, 956, 2, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07582. -/
noncomputable def v07582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 18 ⟨6, 956, 2, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07583. -/
noncomputable def v07583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 19 ⟨6, 956, 2, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07584. -/
noncomputable def v07584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 20 ⟨6, 956, 2, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07585. -/
noncomputable def v07585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 21 ⟨6, 956, 2, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07586. -/
noncomputable def v07586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 22 ⟨6, 956, 2, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07587. -/
noncomputable def v07587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 23 ⟨6, 956, 2, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07588. -/
noncomputable def v07588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 24 ⟨6, 956, 2, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07589. -/
noncomputable def v07589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 25 ⟨6, 956, 2, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07590. -/
noncomputable def v07590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 26 ⟨6, 956, 2, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07591. -/
noncomputable def v07591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 27 ⟨6, 956, 2, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07592. -/
noncomputable def v07592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 28 ⟨6, 956, 2, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07593. -/
noncomputable def v07593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 29 ⟨6, 956, 2, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07594. -/
noncomputable def v07594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 30 ⟨6, 956, 3, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07595. -/
noncomputable def v07595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 31 ⟨6, 956, 3, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07596. -/
noncomputable def v07596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 32 ⟨6, 956, 3, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07597. -/
noncomputable def v07597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 33 ⟨6, 956, 3, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07598. -/
noncomputable def v07598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 34 ⟨6, 956, 3, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07599. -/
noncomputable def v07599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 35 ⟨6, 956, 3, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07600. -/
noncomputable def v07600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 36 ⟨6, 956, 3, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07601. -/
noncomputable def v07601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 37 ⟨6, 956, 3, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07602. -/
noncomputable def v07602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 38 ⟨6, 956, 3, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07603. -/
noncomputable def v07603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 39 ⟨6, 956, 3, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07604. -/
noncomputable def v07604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 40 ⟨6, 956, 3, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07605. -/
noncomputable def v07605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 41 ⟨6, 956, 3, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07606. -/
noncomputable def v07606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 42 ⟨6, 956, 3, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07607. -/
noncomputable def v07607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 43 ⟨6, 956, 3, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07608. -/
noncomputable def v07608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 44 ⟨6, 956, 3, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07609. -/
noncomputable def v07609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 45 ⟨6, 956, 3, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07610. -/
noncomputable def v07610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 46 ⟨6, 956, 3, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07611. -/
noncomputable def v07611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 47 ⟨6, 956, 3, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07612. -/
noncomputable def v07612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 48 ⟨6, 956, 3, 8, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07613. -/
noncomputable def v07613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 49 ⟨6, 956, 3, 8, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07614. -/
noncomputable def v07614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 50 ⟨6, 956, 3, 8, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07615. -/
noncomputable def v07615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 51 ⟨6, 956, 3, 8, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07616. -/
noncomputable def v07616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 52 ⟨6, 956, 3, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07617. -/
noncomputable def v07617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 53 ⟨6, 956, 3, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07618. -/
noncomputable def v07618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 54 ⟨6, 956, 3, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07619. -/
noncomputable def v07619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 55 ⟨6, 956, 3, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07620. -/
noncomputable def v07620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 56 ⟨6, 956, 3, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07621. -/
noncomputable def v07621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 57 ⟨6, 956, 3, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07622. -/
noncomputable def v07622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 58 ⟨6, 956, 3, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07623. -/
noncomputable def v07623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 59 ⟨6, 956, 9, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07624. -/
noncomputable def v07624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 60 ⟨6, 956, 9, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07625. -/
noncomputable def v07625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 61 ⟨6, 956, 9, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07626. -/
noncomputable def v07626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys956
    EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid 62 ⟨6, 956, 9, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07627. -/
noncomputable def v07627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 0 ⟨6, 957, 0, 0, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07628. -/
noncomputable def v07628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 1 ⟨6, 957, 0, 0, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07629. -/
noncomputable def v07629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 2 ⟨6, 957, 0, 0, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07630. -/
noncomputable def v07630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 3 ⟨6, 957, 0, 0, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07631. -/
noncomputable def v07631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 4 ⟨6, 957, 0, 2, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07632. -/
noncomputable def v07632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 5 ⟨6, 957, 0, 2, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07633. -/
noncomputable def v07633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 6 ⟨6, 957, 0, 2, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07634. -/
noncomputable def v07634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 7 ⟨6, 957, 0, 2, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07635. -/
noncomputable def v07635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 8 ⟨6, 957, 0, 2, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07636. -/
noncomputable def v07636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 9 ⟨6, 957, 0, 2, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07637. -/
noncomputable def v07637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 10 ⟨6, 957, 0, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07638. -/
noncomputable def v07638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 11 ⟨6, 957, 0, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07639. -/
noncomputable def v07639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 12 ⟨6, 957, 0, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07640. -/
noncomputable def v07640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 13 ⟨6, 957, 0, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07641. -/
noncomputable def v07641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 14 ⟨6, 957, 0, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07642. -/
noncomputable def v07642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 15 ⟨6, 957, 0, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07643. -/
noncomputable def v07643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 16 ⟨6, 957, 0, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07644. -/
noncomputable def v07644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 17 ⟨6, 957, 0, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07645. -/
noncomputable def v07645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 18 ⟨6, 957, 0, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07646. -/
noncomputable def v07646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 19 ⟨6, 957, 0, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07647. -/
noncomputable def v07647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 20 ⟨6, 957, 0, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07648. -/
noncomputable def v07648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 21 ⟨6, 957, 2, 2, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07649. -/
noncomputable def v07649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 22 ⟨6, 957, 2, 2, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07650. -/
noncomputable def v07650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 23 ⟨6, 957, 2, 2, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07651. -/
noncomputable def v07651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 24 ⟨6, 957, 2, 2, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07652. -/
noncomputable def v07652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 25 ⟨6, 957, 2, 2, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07653. -/
noncomputable def v07653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 26 ⟨6, 957, 2, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07654. -/
noncomputable def v07654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 27 ⟨6, 957, 2, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07655. -/
noncomputable def v07655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 28 ⟨6, 957, 2, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07656. -/
noncomputable def v07656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 29 ⟨6, 957, 2, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07657. -/
noncomputable def v07657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 30 ⟨6, 957, 2, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07658. -/
noncomputable def v07658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 31 ⟨6, 957, 2, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07659. -/
noncomputable def v07659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 32 ⟨6, 957, 2, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07660. -/
noncomputable def v07660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 33 ⟨6, 957, 2, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07661. -/
noncomputable def v07661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 34 ⟨6, 957, 2, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07662. -/
noncomputable def v07662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 35 ⟨6, 957, 2, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07663. -/
noncomputable def v07663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 36 ⟨6, 957, 2, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07664. -/
noncomputable def v07664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 37 ⟨6, 957, 2, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07665. -/
noncomputable def v07665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 38 ⟨6, 957, 2, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07666. -/
noncomputable def v07666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 39 ⟨6, 957, 2, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07667. -/
noncomputable def v07667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 40 ⟨6, 957, 2, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07668. -/
noncomputable def v07668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 41 ⟨6, 957, 2, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07669. -/
noncomputable def v07669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 42 ⟨6, 957, 2, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07670. -/
noncomputable def v07670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 43 ⟨6, 957, 2, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07671. -/
noncomputable def v07671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 44 ⟨6, 957, 2, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07672. -/
noncomputable def v07672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 45 ⟨6, 957, 2, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07673. -/
noncomputable def v07673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 46 ⟨6, 957, 2, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07674. -/
noncomputable def v07674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 47 ⟨6, 957, 2, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07675. -/
noncomputable def v07675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 48 ⟨6, 957, 2, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07676. -/
noncomputable def v07676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 49 ⟨6, 957, 2, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07677. -/
noncomputable def v07677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 50 ⟨6, 957, 2, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07678. -/
noncomputable def v07678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 51 ⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07679. -/
noncomputable def v07679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 52 ⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07680. -/
noncomputable def v07680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 53 ⟨6, 957, 3, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07681. -/
noncomputable def v07681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 54 ⟨6, 957, 3, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07682. -/
noncomputable def v07682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 55 ⟨6, 957, 3, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07683. -/
noncomputable def v07683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 56 ⟨6, 957, 3, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07684. -/
noncomputable def v07684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 57 ⟨6, 957, 3, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07685. -/
noncomputable def v07685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 58 ⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07686. -/
noncomputable def v07686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 59 ⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07687. -/
noncomputable def v07687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 60 ⟨6, 957, 3, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07688. -/
noncomputable def v07688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 61 ⟨6, 957, 3, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07689. -/
noncomputable def v07689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 62 ⟨6, 957, 3, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07690. -/
noncomputable def v07690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 63 ⟨6, 957, 3, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07691. -/
noncomputable def v07691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 64 ⟨6, 957, 3, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07692. -/
noncomputable def v07692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 65 ⟨6, 957, 3, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07693. -/
noncomputable def v07693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 66 ⟨6, 957, 3, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07694. -/
noncomputable def v07694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 67 ⟨6, 957, 3, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07695. -/
noncomputable def v07695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 68 ⟨6, 957, 3, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07696. -/
noncomputable def v07696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 69 ⟨6, 957, 3, 8, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07697. -/
noncomputable def v07697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 70 ⟨6, 957, 3, 8, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07698. -/
noncomputable def v07698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 71 ⟨6, 957, 3, 8, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07699. -/
noncomputable def v07699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 72 ⟨6, 957, 3, 8, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07700. -/
noncomputable def v07700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 73 ⟨6, 957, 3, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07701. -/
noncomputable def v07701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 74 ⟨6, 957, 3, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07702. -/
noncomputable def v07702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 75 ⟨6, 957, 3, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07703. -/
noncomputable def v07703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 76 ⟨6, 957, 3, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07704. -/
noncomputable def v07704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 77 ⟨6, 957, 3, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07705. -/
noncomputable def v07705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 78 ⟨6, 957, 3, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07706. -/
noncomputable def v07706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 79 ⟨6, 957, 3, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07707. -/
noncomputable def v07707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 80 ⟨6, 957, 9, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07708. -/
noncomputable def v07708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 81 ⟨6, 957, 9, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07709. -/
noncomputable def v07709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 82 ⟨6, 957, 9, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07710. -/
noncomputable def v07710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys957
    EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid 83 ⟨6, 957, 9, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07711. -/
noncomputable def v07711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 0 ⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07712. -/
noncomputable def v07712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 1 ⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07713. -/
noncomputable def v07713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 2 ⟨6, 958, 1, 1, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07714. -/
noncomputable def v07714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 3 ⟨6, 958, 1, 1, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07715. -/
noncomputable def v07715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 4 ⟨6, 958, 1, 1, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07716. -/
noncomputable def v07716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 5 ⟨6, 958, 1, 1, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07717. -/
noncomputable def v07717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 6 ⟨6, 958, 1, 2, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07718. -/
noncomputable def v07718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 7 ⟨6, 958, 1, 2, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07719. -/
noncomputable def v07719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 8 ⟨6, 958, 1, 2, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07720. -/
noncomputable def v07720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 9 ⟨6, 958, 1, 2, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07721. -/
noncomputable def v07721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 10 ⟨6, 958, 1, 2, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07722. -/
noncomputable def v07722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 11 ⟨6, 958, 1, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07723. -/
noncomputable def v07723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 12 ⟨6, 958, 1, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07724. -/
noncomputable def v07724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 13 ⟨6, 958, 1, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07725. -/
noncomputable def v07725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 14 ⟨6, 958, 1, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07726. -/
noncomputable def v07726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 15 ⟨6, 958, 1, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07727. -/
noncomputable def v07727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 16 ⟨6, 958, 1, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07728. -/
noncomputable def v07728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 17 ⟨6, 958, 1, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07729. -/
noncomputable def v07729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 18 ⟨6, 958, 1, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07730. -/
noncomputable def v07730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 19 ⟨6, 958, 1, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07731. -/
noncomputable def v07731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 20 ⟨6, 958, 1, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07732. -/
noncomputable def v07732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 21 ⟨6, 958, 1, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07733. -/
noncomputable def v07733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 22 ⟨6, 958, 1, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07734. -/
noncomputable def v07734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 23 ⟨6, 958, 1, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07735. -/
noncomputable def v07735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 24 ⟨6, 958, 1, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07736. -/
noncomputable def v07736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 25 ⟨6, 958, 1, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07737. -/
noncomputable def v07737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 26 ⟨6, 958, 1, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07738. -/
noncomputable def v07738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 27 ⟨6, 958, 1, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07739. -/
noncomputable def v07739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 28 ⟨6, 958, 1, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07740. -/
noncomputable def v07740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 29 ⟨6, 958, 1, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07741. -/
noncomputable def v07741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 30 ⟨6, 958, 1, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07742. -/
noncomputable def v07742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 31 ⟨6, 958, 1, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07743. -/
noncomputable def v07743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 32 ⟨6, 958, 1, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07744. -/
noncomputable def v07744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 33 ⟨6, 958, 1, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07745. -/
noncomputable def v07745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 34 ⟨6, 958, 1, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07746. -/
noncomputable def v07746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 35 ⟨6, 958, 1, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07747. -/
noncomputable def v07747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 36 ⟨6, 958, 1, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07748. -/
noncomputable def v07748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 37 ⟨6, 958, 1, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07749. -/
noncomputable def v07749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 38 ⟨6, 958, 2, 2, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07750. -/
noncomputable def v07750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 39 ⟨6, 958, 2, 2, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07751. -/
noncomputable def v07751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 40 ⟨6, 958, 2, 2, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07752. -/
noncomputable def v07752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 41 ⟨6, 958, 2, 2, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07753. -/
noncomputable def v07753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 42 ⟨6, 958, 2, 2, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07754. -/
noncomputable def v07754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 43 ⟨6, 958, 2, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07755. -/
noncomputable def v07755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 44 ⟨6, 958, 2, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07756. -/
noncomputable def v07756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 45 ⟨6, 958, 2, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07757. -/
noncomputable def v07757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 46 ⟨6, 958, 2, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07758. -/
noncomputable def v07758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 47 ⟨6, 958, 2, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07759. -/
noncomputable def v07759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 48 ⟨6, 958, 2, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07760. -/
noncomputable def v07760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 49 ⟨6, 958, 2, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07761. -/
noncomputable def v07761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 50 ⟨6, 958, 2, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07762. -/
noncomputable def v07762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 51 ⟨6, 958, 2, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07763. -/
noncomputable def v07763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 52 ⟨6, 958, 2, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07764. -/
noncomputable def v07764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 53 ⟨6, 958, 2, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07765. -/
noncomputable def v07765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 54 ⟨6, 958, 2, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07766. -/
noncomputable def v07766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 55 ⟨6, 958, 2, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07767. -/
noncomputable def v07767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 56 ⟨6, 958, 2, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07768. -/
noncomputable def v07768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 57 ⟨6, 958, 2, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07769. -/
noncomputable def v07769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 58 ⟨6, 958, 2, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07770. -/
noncomputable def v07770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 59 ⟨6, 958, 2, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07771. -/
noncomputable def v07771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 60 ⟨6, 958, 2, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07772. -/
noncomputable def v07772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 61 ⟨6, 958, 2, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07773. -/
noncomputable def v07773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 62 ⟨6, 958, 2, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07774. -/
noncomputable def v07774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 63 ⟨6, 958, 2, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07775. -/
noncomputable def v07775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 64 ⟨6, 958, 2, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07776. -/
noncomputable def v07776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 65 ⟨6, 958, 2, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07777. -/
noncomputable def v07777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 66 ⟨6, 958, 2, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07778. -/
noncomputable def v07778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 67 ⟨6, 958, 2, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07779. -/
noncomputable def v07779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 68 ⟨6, 958, 2, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07780. -/
noncomputable def v07780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 69 ⟨6, 958, 2, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07781. -/
noncomputable def v07781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 70 ⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07782. -/
noncomputable def v07782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 71 ⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07783. -/
noncomputable def v07783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 72 ⟨6, 958, 3, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07784. -/
noncomputable def v07784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 73 ⟨6, 958, 3, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07785. -/
noncomputable def v07785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 74 ⟨6, 958, 3, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07786. -/
noncomputable def v07786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 75 ⟨6, 958, 3, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07787. -/
noncomputable def v07787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 76 ⟨6, 958, 3, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07788. -/
noncomputable def v07788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 77 ⟨6, 958, 3, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07789. -/
noncomputable def v07789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 78 ⟨6, 958, 3, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07790. -/
noncomputable def v07790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 79 ⟨6, 958, 3, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07791. -/
noncomputable def v07791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 80 ⟨6, 958, 3, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07792. -/
noncomputable def v07792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 81 ⟨6, 958, 3, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07793. -/
noncomputable def v07793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 82 ⟨6, 958, 3, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07794. -/
noncomputable def v07794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 83 ⟨6, 958, 3, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07795. -/
noncomputable def v07795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 84 ⟨6, 958, 3, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07796. -/
noncomputable def v07796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 85 ⟨6, 958, 3, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07797. -/
noncomputable def v07797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 86 ⟨6, 958, 3, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07798. -/
noncomputable def v07798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 87 ⟨6, 958, 3, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07799. -/
noncomputable def v07799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 88 ⟨6, 958, 3, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07800. -/
noncomputable def v07800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 89 ⟨6, 958, 3, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07801. -/
noncomputable def v07801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 90 ⟨6, 958, 3, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07802. -/
noncomputable def v07802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 91 ⟨6, 958, 3, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07803. -/
noncomputable def v07803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 92 ⟨6, 958, 3, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07804. -/
noncomputable def v07804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 93 ⟨6, 958, 3, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07805. -/
noncomputable def v07805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 94 ⟨6, 958, 3, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07806. -/
noncomputable def v07806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 95 ⟨6, 958, 3, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07807. -/
noncomputable def v07807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 96 ⟨6, 958, 3, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07808. -/
noncomputable def v07808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 97 ⟨6, 958, 3, 8, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07809. -/
noncomputable def v07809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 98 ⟨6, 958, 3, 8, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07810. -/
noncomputable def v07810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 99 ⟨6, 958, 3, 8, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07811. -/
noncomputable def v07811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 100 ⟨6, 958, 3, 8, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07812. -/
noncomputable def v07812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 101 ⟨6, 958, 3, 8, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07813. -/
noncomputable def v07813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 102 ⟨6, 958, 3, 8, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07814. -/
noncomputable def v07814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 103 ⟨6, 958, 3, 8, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07815. -/
noncomputable def v07815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 104 ⟨6, 958, 3, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07816. -/
noncomputable def v07816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 105 ⟨6, 958, 3, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07817. -/
noncomputable def v07817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 106 ⟨6, 958, 3, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07818. -/
noncomputable def v07818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 107 ⟨6, 958, 3, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07819. -/
noncomputable def v07819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 108 ⟨6, 958, 3, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07820. -/
noncomputable def v07820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 109 ⟨6, 958, 3, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07821. -/
noncomputable def v07821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 110 ⟨6, 958, 3, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07822. -/
noncomputable def v07822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 111 ⟨6, 958, 5, 5, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07823. -/
noncomputable def v07823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 112 ⟨6, 958, 5, 5, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07824. -/
noncomputable def v07824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 113 ⟨6, 958, 5, 5, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07825. -/
noncomputable def v07825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 114 ⟨6, 958, 5, 5, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07826. -/
noncomputable def v07826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 115 ⟨6, 958, 5, 5, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07827. -/
noncomputable def v07827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 116 ⟨6, 958, 5, 5, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07828. -/
noncomputable def v07828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 117 ⟨6, 958, 5, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07829. -/
noncomputable def v07829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 118 ⟨6, 958, 5, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07830. -/
noncomputable def v07830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 119 ⟨6, 958, 5, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07831. -/
noncomputable def v07831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 120 ⟨6, 958, 5, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07832. -/
noncomputable def v07832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 121 ⟨6, 958, 5, 7, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07833. -/
noncomputable def v07833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 122 ⟨6, 958, 5, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07834. -/
noncomputable def v07834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 123 ⟨6, 958, 5, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07835. -/
noncomputable def v07835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 124 ⟨6, 958, 5, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07836. -/
noncomputable def v07836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 125 ⟨6, 958, 5, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07837. -/
noncomputable def v07837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 126 ⟨6, 958, 5, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07838. -/
noncomputable def v07838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 127 ⟨6, 958, 5, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07839. -/
noncomputable def v07839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 128 ⟨6, 958, 5, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07840. -/
noncomputable def v07840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 129 ⟨6, 958, 5, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07841. -/
noncomputable def v07841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 130 ⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07842. -/
noncomputable def v07842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 131 ⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07843. -/
noncomputable def v07843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 132 ⟨6, 958, 7, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07844. -/
noncomputable def v07844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 133 ⟨6, 958, 7, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07845. -/
noncomputable def v07845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 134 ⟨6, 958, 7, 7, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07846. -/
noncomputable def v07846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 135 ⟨6, 958, 7, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07847. -/
noncomputable def v07847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 136 ⟨6, 958, 7, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07848. -/
noncomputable def v07848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 137 ⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07849. -/
noncomputable def v07849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 138 ⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07850. -/
noncomputable def v07850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 139 ⟨6, 958, 7, 8, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07851. -/
noncomputable def v07851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 140 ⟨6, 958, 7, 8, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07852. -/
noncomputable def v07852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 141 ⟨6, 958, 7, 8, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07853. -/
noncomputable def v07853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 142 ⟨6, 958, 7, 8, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07854. -/
noncomputable def v07854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 143 ⟨6, 958, 7, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07855. -/
noncomputable def v07855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 144 ⟨6, 958, 7, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07856. -/
noncomputable def v07856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 145 ⟨6, 958, 7, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07857. -/
noncomputable def v07857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 146 ⟨6, 958, 7, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07858. -/
noncomputable def v07858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 147 ⟨6, 958, 7, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07859. -/
noncomputable def v07859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 148 ⟨6, 958, 7, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07860. -/
noncomputable def v07860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 149 ⟨6, 958, 7, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07861. -/
noncomputable def v07861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 150 ⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07862. -/
noncomputable def v07862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 151 ⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07863. -/
noncomputable def v07863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 152 ⟨6, 958, 9, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07864. -/
noncomputable def v07864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 153 ⟨6, 958, 9, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07865. -/
noncomputable def v07865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 154 ⟨6, 958, 9, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07866. -/
noncomputable def v07866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys958
    EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid 155 ⟨6, 958, 9, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07867. -/
noncomputable def v07867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 0 ⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07868. -/
noncomputable def v07868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 1 ⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07869. -/
noncomputable def v07869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 2 ⟨6, 959, 0, 0, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07870. -/
noncomputable def v07870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 3 ⟨6, 959, 0, 0, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07871. -/
noncomputable def v07871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 4 ⟨6, 959, 0, 0, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07872. -/
noncomputable def v07872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 5 ⟨6, 959, 0, 0, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07873. -/
noncomputable def v07873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 6 ⟨6, 959, 0, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07874. -/
noncomputable def v07874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 7 ⟨6, 959, 0, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07875. -/
noncomputable def v07875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 8 ⟨6, 959, 0, 1, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07876. -/
noncomputable def v07876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 9 ⟨6, 959, 0, 1, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 07877. -/
noncomputable def v07877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 10 ⟨6, 959, 0, 1, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07878. -/
noncomputable def v07878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 11 ⟨6, 959, 0, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07879. -/
noncomputable def v07879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 12 ⟨6, 959, 0, 2, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07880. -/
noncomputable def v07880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 13 ⟨6, 959, 0, 2, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07881. -/
noncomputable def v07881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 14 ⟨6, 959, 0, 2, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07882. -/
noncomputable def v07882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 15 ⟨6, 959, 0, 2, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07883. -/
noncomputable def v07883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 16 ⟨6, 959, 0, 2, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07884. -/
noncomputable def v07884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 17 ⟨6, 959, 0, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07885. -/
noncomputable def v07885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 18 ⟨6, 959, 0, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07886. -/
noncomputable def v07886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 19 ⟨6, 959, 0, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07887. -/
noncomputable def v07887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 20 ⟨6, 959, 0, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07888. -/
noncomputable def v07888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 21 ⟨6, 959, 0, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07889. -/
noncomputable def v07889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 22 ⟨6, 959, 0, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07890. -/
noncomputable def v07890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 23 ⟨6, 959, 0, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07891. -/
noncomputable def v07891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 24 ⟨6, 959, 0, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07892. -/
noncomputable def v07892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 25 ⟨6, 959, 0, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07893. -/
noncomputable def v07893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 26 ⟨6, 959, 0, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07894. -/
noncomputable def v07894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 27 ⟨6, 959, 0, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07895. -/
noncomputable def v07895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 28 ⟨6, 959, 0, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07896. -/
noncomputable def v07896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 29 ⟨6, 959, 0, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07897. -/
noncomputable def v07897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 30 ⟨6, 959, 0, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07898. -/
noncomputable def v07898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 31 ⟨6, 959, 0, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07899. -/
noncomputable def v07899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 32 ⟨6, 959, 0, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07900. -/
noncomputable def v07900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 33 ⟨6, 959, 0, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07901. -/
noncomputable def v07901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 34 ⟨6, 959, 0, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07902. -/
noncomputable def v07902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 35 ⟨6, 959, 0, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07903. -/
noncomputable def v07903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 36 ⟨6, 959, 0, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07904. -/
noncomputable def v07904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 37 ⟨6, 959, 0, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07905. -/
noncomputable def v07905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 38 ⟨6, 959, 0, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07906. -/
noncomputable def v07906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 39 ⟨6, 959, 0, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07907. -/
noncomputable def v07907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 40 ⟨6, 959, 0, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07908. -/
noncomputable def v07908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 41 ⟨6, 959, 0, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07909. -/
noncomputable def v07909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 42 ⟨6, 959, 0, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07910. -/
noncomputable def v07910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 43 ⟨6, 959, 0, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07911. -/
noncomputable def v07911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 44 ⟨6, 959, 1, 1, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07912. -/
noncomputable def v07912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 45 ⟨6, 959, 1, 1, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07913. -/
noncomputable def v07913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 46 ⟨6, 959, 1, 1, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07914. -/
noncomputable def v07914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 47 ⟨6, 959, 1, 1, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07915. -/
noncomputable def v07915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 48 ⟨6, 959, 1, 1, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07916. -/
noncomputable def v07916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 49 ⟨6, 959, 1, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07917. -/
noncomputable def v07917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 50 ⟨6, 959, 1, 2, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07918. -/
noncomputable def v07918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 51 ⟨6, 959, 1, 2, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07919. -/
noncomputable def v07919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 52 ⟨6, 959, 1, 2, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07920. -/
noncomputable def v07920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 53 ⟨6, 959, 1, 2, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07921. -/
noncomputable def v07921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 54 ⟨6, 959, 1, 2, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07922. -/
noncomputable def v07922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 55 ⟨6, 959, 1, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07923. -/
noncomputable def v07923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 56 ⟨6, 959, 1, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07924. -/
noncomputable def v07924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 57 ⟨6, 959, 1, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07925. -/
noncomputable def v07925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 58 ⟨6, 959, 1, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07926. -/
noncomputable def v07926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 59 ⟨6, 959, 1, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07927. -/
noncomputable def v07927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 60 ⟨6, 959, 1, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07928. -/
noncomputable def v07928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 61 ⟨6, 959, 1, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07929. -/
noncomputable def v07929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 62 ⟨6, 959, 1, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07930. -/
noncomputable def v07930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 63 ⟨6, 959, 1, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07931. -/
noncomputable def v07931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 64 ⟨6, 959, 1, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07932. -/
noncomputable def v07932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 65 ⟨6, 959, 1, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07933. -/
noncomputable def v07933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 66 ⟨6, 959, 1, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07934. -/
noncomputable def v07934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 67 ⟨6, 959, 1, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07935. -/
noncomputable def v07935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 68 ⟨6, 959, 1, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07936. -/
noncomputable def v07936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 69 ⟨6, 959, 1, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07937. -/
noncomputable def v07937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 70 ⟨6, 959, 1, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07938. -/
noncomputable def v07938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 71 ⟨6, 959, 1, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07939. -/
noncomputable def v07939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 72 ⟨6, 959, 1, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07940. -/
noncomputable def v07940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 73 ⟨6, 959, 1, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07941. -/
noncomputable def v07941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 74 ⟨6, 959, 1, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07942. -/
noncomputable def v07942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 75 ⟨6, 959, 1, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07943. -/
noncomputable def v07943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 76 ⟨6, 959, 1, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07944. -/
noncomputable def v07944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 77 ⟨6, 959, 1, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07945. -/
noncomputable def v07945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 78 ⟨6, 959, 1, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07946. -/
noncomputable def v07946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 79 ⟨6, 959, 1, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07947. -/
noncomputable def v07947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 80 ⟨6, 959, 1, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07948. -/
noncomputable def v07948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 81 ⟨6, 959, 1, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07949. -/
noncomputable def v07949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 82 ⟨6, 959, 2, 2, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07950. -/
noncomputable def v07950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 83 ⟨6, 959, 2, 2, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07951. -/
noncomputable def v07951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 84 ⟨6, 959, 2, 2, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07952. -/
noncomputable def v07952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 85 ⟨6, 959, 2, 2, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07953. -/
noncomputable def v07953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 86 ⟨6, 959, 2, 2, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07954. -/
noncomputable def v07954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 87 ⟨6, 959, 2, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07955. -/
noncomputable def v07955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 88 ⟨6, 959, 2, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07956. -/
noncomputable def v07956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 89 ⟨6, 959, 2, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07957. -/
noncomputable def v07957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 90 ⟨6, 959, 2, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07958. -/
noncomputable def v07958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 91 ⟨6, 959, 2, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07959. -/
noncomputable def v07959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 92 ⟨6, 959, 2, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07960. -/
noncomputable def v07960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 93 ⟨6, 959, 2, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07961. -/
noncomputable def v07961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 94 ⟨6, 959, 2, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07962. -/
noncomputable def v07962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 95 ⟨6, 959, 2, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07963. -/
noncomputable def v07963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 96 ⟨6, 959, 2, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07964. -/
noncomputable def v07964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 97 ⟨6, 959, 2, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07965. -/
noncomputable def v07965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 98 ⟨6, 959, 2, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07966. -/
noncomputable def v07966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 99 ⟨6, 959, 2, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07967. -/
noncomputable def v07967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 100 ⟨6, 959, 2, 5, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07968. -/
noncomputable def v07968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 101 ⟨6, 959, 2, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07969. -/
noncomputable def v07969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 102 ⟨6, 959, 2, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07970. -/
noncomputable def v07970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 103 ⟨6, 959, 2, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07971. -/
noncomputable def v07971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 104 ⟨6, 959, 2, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07972. -/
noncomputable def v07972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 105 ⟨6, 959, 2, 7, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07973. -/
noncomputable def v07973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 106 ⟨6, 959, 2, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07974. -/
noncomputable def v07974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 107 ⟨6, 959, 2, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07975. -/
noncomputable def v07975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 108 ⟨6, 959, 2, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07976. -/
noncomputable def v07976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 109 ⟨6, 959, 2, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07977. -/
noncomputable def v07977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 110 ⟨6, 959, 2, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07978. -/
noncomputable def v07978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 111 ⟨6, 959, 2, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07979. -/
noncomputable def v07979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 112 ⟨6, 959, 2, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07980. -/
noncomputable def v07980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 113 ⟨6, 959, 2, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07981. -/
noncomputable def v07981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 114 ⟨6, 959, 3, 3, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07982. -/
noncomputable def v07982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 115 ⟨6, 959, 3, 3, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07983. -/
noncomputable def v07983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 116 ⟨6, 959, 3, 3, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07984. -/
noncomputable def v07984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 117 ⟨6, 959, 3, 3, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07985. -/
noncomputable def v07985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 118 ⟨6, 959, 3, 3, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07986. -/
noncomputable def v07986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 119 ⟨6, 959, 3, 3, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07987. -/
noncomputable def v07987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 120 ⟨6, 959, 3, 3, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07988. -/
noncomputable def v07988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 121 ⟨6, 959, 3, 4, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07989. -/
noncomputable def v07989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 122 ⟨6, 959, 3, 4, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07990. -/
noncomputable def v07990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 123 ⟨6, 959, 3, 4, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07991. -/
noncomputable def v07991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 124 ⟨6, 959, 3, 4, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07992. -/
noncomputable def v07992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 125 ⟨6, 959, 3, 4, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07993. -/
noncomputable def v07993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 126 ⟨6, 959, 3, 4, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07994. -/
noncomputable def v07994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 127 ⟨6, 959, 3, 5, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07995. -/
noncomputable def v07995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 128 ⟨6, 959, 3, 5, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07996. -/
noncomputable def v07996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 129 ⟨6, 959, 3, 5, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07997. -/
noncomputable def v07997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 130 ⟨6, 959, 3, 5, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07998. -/
noncomputable def v07998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 131 ⟨6, 959, 3, 5, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 07999. -/
noncomputable def v07999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 132 ⟨6, 959, 3, 5, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08000. -/
noncomputable def v08000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 133 ⟨6, 959, 3, 5, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08001. -/
noncomputable def v08001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 134 ⟨6, 959, 3, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08002. -/
noncomputable def v08002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 135 ⟨6, 959, 3, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08003. -/
noncomputable def v08003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 136 ⟨6, 959, 3, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08004. -/
noncomputable def v08004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 137 ⟨6, 959, 3, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08005. -/
noncomputable def v08005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 138 ⟨6, 959, 3, 7, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08006. -/
noncomputable def v08006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 139 ⟨6, 959, 3, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08007. -/
noncomputable def v08007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 140 ⟨6, 959, 3, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08008. -/
noncomputable def v08008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 141 ⟨6, 959, 3, 8, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08009. -/
noncomputable def v08009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 142 ⟨6, 959, 3, 8, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08010. -/
noncomputable def v08010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 143 ⟨6, 959, 3, 8, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08011. -/
noncomputable def v08011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 144 ⟨6, 959, 3, 8, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08012. -/
noncomputable def v08012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 145 ⟨6, 959, 3, 8, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08013. -/
noncomputable def v08013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 146 ⟨6, 959, 3, 8, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08014. -/
noncomputable def v08014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 147 ⟨6, 959, 3, 8, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08015. -/
noncomputable def v08015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 148 ⟨6, 959, 3, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08016. -/
noncomputable def v08016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 149 ⟨6, 959, 3, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08017. -/
noncomputable def v08017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 150 ⟨6, 959, 3, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08018. -/
noncomputable def v08018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 151 ⟨6, 959, 3, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08019. -/
noncomputable def v08019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 152 ⟨6, 959, 3, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08020. -/
noncomputable def v08020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 153 ⟨6, 959, 3, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08021. -/
noncomputable def v08021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 154 ⟨6, 959, 3, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08022. -/
noncomputable def v08022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 155 ⟨6, 959, 5, 5, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08023. -/
noncomputable def v08023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 156 ⟨6, 959, 5, 5, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08024. -/
noncomputable def v08024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 157 ⟨6, 959, 5, 5, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08025. -/
noncomputable def v08025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 158 ⟨6, 959, 5, 5, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08026. -/
noncomputable def v08026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 159 ⟨6, 959, 5, 5, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08027. -/
noncomputable def v08027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 160 ⟨6, 959, 5, 5, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08028. -/
noncomputable def v08028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 161 ⟨6, 959, 5, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08029. -/
noncomputable def v08029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 162 ⟨6, 959, 5, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08030. -/
noncomputable def v08030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 163 ⟨6, 959, 5, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08031. -/
noncomputable def v08031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 164 ⟨6, 959, 5, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08032. -/
noncomputable def v08032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 165 ⟨6, 959, 5, 7, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08033. -/
noncomputable def v08033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 166 ⟨6, 959, 5, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08034. -/
noncomputable def v08034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 167 ⟨6, 959, 5, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08035. -/
noncomputable def v08035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 168 ⟨6, 959, 5, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08036. -/
noncomputable def v08036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 169 ⟨6, 959, 5, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08037. -/
noncomputable def v08037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 170 ⟨6, 959, 5, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08038. -/
noncomputable def v08038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 171 ⟨6, 959, 5, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08039. -/
noncomputable def v08039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 172 ⟨6, 959, 5, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08040. -/
noncomputable def v08040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 173 ⟨6, 959, 5, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08041. -/
noncomputable def v08041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 174 ⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08042. -/
noncomputable def v08042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 175 ⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08043. -/
noncomputable def v08043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 176 ⟨6, 959, 7, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08044. -/
noncomputable def v08044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 177 ⟨6, 959, 7, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08045. -/
noncomputable def v08045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 178 ⟨6, 959, 7, 7, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08046. -/
noncomputable def v08046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 179 ⟨6, 959, 7, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08047. -/
noncomputable def v08047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 180 ⟨6, 959, 7, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08048. -/
noncomputable def v08048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 181 ⟨6, 959, 7, 8, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08049. -/
noncomputable def v08049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 182 ⟨6, 959, 7, 8, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08050. -/
noncomputable def v08050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 183 ⟨6, 959, 7, 8, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08051. -/
noncomputable def v08051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 184 ⟨6, 959, 7, 8, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08052. -/
noncomputable def v08052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 185 ⟨6, 959, 7, 8, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08053. -/
noncomputable def v08053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 186 ⟨6, 959, 7, 8, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08054. -/
noncomputable def v08054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 187 ⟨6, 959, 7, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08055. -/
noncomputable def v08055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 188 ⟨6, 959, 7, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08056. -/
noncomputable def v08056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 189 ⟨6, 959, 7, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08057. -/
noncomputable def v08057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 190 ⟨6, 959, 7, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08058. -/
noncomputable def v08058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 191 ⟨6, 959, 7, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08059. -/
noncomputable def v08059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 192 ⟨6, 959, 7, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08060. -/
noncomputable def v08060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 193 ⟨6, 959, 7, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08061. -/
noncomputable def v08061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 194 ⟨6, 959, 9, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08062. -/
noncomputable def v08062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 195 ⟨6, 959, 9, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08063. -/
noncomputable def v08063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 196 ⟨6, 959, 9, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08064. -/
noncomputable def v08064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 197 ⟨6, 959, 9, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08065. -/
noncomputable def v08065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 198 ⟨6, 959, 9, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08066. -/
noncomputable def v08066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys959
    EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid 199 ⟨6, 959, 9, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08067. -/
noncomputable def v08067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 0 ⟨6, 1022, 1, 1, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08068. -/
noncomputable def v08068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 1 ⟨6, 1022, 1, 1, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08069. -/
noncomputable def v08069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 2 ⟨6, 1022, 1, 1, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08070. -/
noncomputable def v08070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 3 ⟨6, 1022, 1, 1, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08071. -/
noncomputable def v08071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 4 ⟨6, 1022, 1, 1, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08072. -/
noncomputable def v08072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 5 ⟨6, 1022, 1, 1, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08073. -/
noncomputable def v08073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 6 ⟨6, 1022, 1, 2, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08074. -/
noncomputable def v08074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 7 ⟨6, 1022, 1, 2, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08075. -/
noncomputable def v08075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 8 ⟨6, 1022, 1, 2, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08076. -/
noncomputable def v08076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 9 ⟨6, 1022, 1, 2, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08077. -/
noncomputable def v08077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 10 ⟨6, 1022, 1, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08078. -/
noncomputable def v08078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 11 ⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08079. -/
noncomputable def v08079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 12 ⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08080. -/
noncomputable def v08080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 13 ⟨6, 1022, 1, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08081. -/
noncomputable def v08081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 14 ⟨6, 1022, 1, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08082. -/
noncomputable def v08082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 15 ⟨6, 1022, 1, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08083. -/
noncomputable def v08083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 16 ⟨6, 1022, 1, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08084. -/
noncomputable def v08084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 17 ⟨6, 1022, 1, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08085. -/
noncomputable def v08085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 18 ⟨6, 1022, 1, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08086. -/
noncomputable def v08086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 19 ⟨6, 1022, 1, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08087. -/
noncomputable def v08087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 20 ⟨6, 1022, 1, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08088. -/
noncomputable def v08088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 21 ⟨6, 1022, 1, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08089. -/
noncomputable def v08089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 22 ⟨6, 1022, 1, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08090. -/
noncomputable def v08090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 23 ⟨6, 1022, 1, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08091. -/
noncomputable def v08091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 24 ⟨6, 1022, 1, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08092. -/
noncomputable def v08092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 25 ⟨6, 1022, 1, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08093. -/
noncomputable def v08093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 26 ⟨6, 1022, 1, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08094. -/
noncomputable def v08094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 27 ⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08095. -/
noncomputable def v08095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 28 ⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08096. -/
noncomputable def v08096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 29 ⟨6, 1022, 1, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08097. -/
noncomputable def v08097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 30 ⟨6, 1022, 1, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08098. -/
noncomputable def v08098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 31 ⟨6, 1022, 1, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08099. -/
noncomputable def v08099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 32 ⟨6, 1022, 1, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08100. -/
noncomputable def v08100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 33 ⟨6, 1022, 1, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08101. -/
noncomputable def v08101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 34 ⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08102. -/
noncomputable def v08102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 35 ⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08103. -/
noncomputable def v08103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 36 ⟨6, 1022, 1, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08104. -/
noncomputable def v08104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 37 ⟨6, 1022, 1, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08105. -/
noncomputable def v08105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 38 ⟨6, 1022, 1, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08106. -/
noncomputable def v08106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 39 ⟨6, 1022, 1, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08107. -/
noncomputable def v08107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 40 ⟨6, 1022, 3, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08108. -/
noncomputable def v08108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 41 ⟨6, 1022, 3, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08109. -/
noncomputable def v08109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 42 ⟨6, 1022, 3, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08110. -/
noncomputable def v08110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 43 ⟨6, 1022, 3, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08111. -/
noncomputable def v08111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 44 ⟨6, 1022, 3, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08112. -/
noncomputable def v08112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 45 ⟨6, 1022, 3, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08113. -/
noncomputable def v08113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 46 ⟨6, 1022, 3, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08114. -/
noncomputable def v08114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 47 ⟨6, 1022, 3, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08115. -/
noncomputable def v08115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 48 ⟨6, 1022, 3, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08116. -/
noncomputable def v08116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 49 ⟨6, 1022, 3, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08117. -/
noncomputable def v08117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 50 ⟨6, 1022, 3, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08118. -/
noncomputable def v08118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 51 ⟨6, 1022, 3, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08119. -/
noncomputable def v08119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 52 ⟨6, 1022, 3, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08120. -/
noncomputable def v08120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 53 ⟨6, 1022, 3, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08121. -/
noncomputable def v08121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 54 ⟨6, 1022, 3, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08122. -/
noncomputable def v08122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 55 ⟨6, 1022, 3, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08123. -/
noncomputable def v08123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 56 ⟨6, 1022, 3, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08124. -/
noncomputable def v08124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 57 ⟨6, 1022, 3, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08125. -/
noncomputable def v08125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 58 ⟨6, 1022, 3, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08126. -/
noncomputable def v08126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 59 ⟨6, 1022, 3, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08127. -/
noncomputable def v08127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 60 ⟨6, 1022, 3, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08128. -/
noncomputable def v08128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 61 ⟨6, 1022, 3, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08129. -/
noncomputable def v08129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 62 ⟨6, 1022, 3, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08130. -/
noncomputable def v08130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 63 ⟨6, 1022, 3, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08131. -/
noncomputable def v08131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 64 ⟨6, 1022, 3, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08132. -/
noncomputable def v08132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 65 ⟨6, 1022, 3, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08133. -/
noncomputable def v08133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 66 ⟨6, 1022, 9, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08134. -/
noncomputable def v08134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 67 ⟨6, 1022, 9, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08135. -/
noncomputable def v08135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 68 ⟨6, 1022, 9, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08136. -/
noncomputable def v08136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1022
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid 69 ⟨6, 1022, 9, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
end EN.Certificate.SharedKeys
