/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The verified pattern and serialization equality for canonical key entry 04466. -/
noncomputable def v04466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys511
    EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid 0 ⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04467. -/
noncomputable def v04467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys511
    EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid 1 ⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04468. -/
noncomputable def v04468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys511
    EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid 2 ⟨6, 511, 0, 0, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04469. -/
noncomputable def v04469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys511
    EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid 3 ⟨6, 511, 0, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04470. -/
noncomputable def v04470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys511
    EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid 4 ⟨6, 511, 0, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04471. -/
noncomputable def v04471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys511
    EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid 5 ⟨6, 511, 0, 1, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04472. -/
noncomputable def v04472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys511
    EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid 6 ⟨6, 511, 0, 1, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04473. -/
noncomputable def v04473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys511
    EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid 7 ⟨6, 511, 0, 1, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04474. -/
noncomputable def v04474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys511
    EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid 8 ⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04475. -/
noncomputable def v04475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys511
    EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid 9 ⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04476. -/
noncomputable def v04476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys511
    EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid 10 ⟨6, 511, 1, 1, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04477. -/
noncomputable def v04477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys511
    EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid 11 ⟨6, 511, 1, 1, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04478. -/
noncomputable def v04478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys511
    EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid 12 ⟨6, 511, 1, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04479. -/
noncomputable def v04479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys511
    EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid 13 ⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04480. -/
noncomputable def v04480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys511
    EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid 14 ⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04481. -/
noncomputable def v04481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys511
    EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid 15 ⟨6, 511, 1, 2, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04482. -/
noncomputable def v04482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys511
    EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid 16 ⟨6, 511, 1, 2, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04483. -/
noncomputable def v04483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys511
    EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid 17 ⟨6, 511, 1, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04484. -/
noncomputable def v04484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys511
    EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid 18 ⟨6, 511, 1, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04485. -/
noncomputable def v04485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys511
    EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid 19 ⟨6, 511, 1, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04486. -/
noncomputable def v04486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys511
    EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid 20 ⟨6, 511, 1, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04487. -/
noncomputable def v04487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys511
    EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid 21 ⟨6, 511, 1, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04488. -/
noncomputable def v04488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys511
    EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid 22 ⟨6, 511, 1, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04489. -/
noncomputable def v04489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys511
    EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid 23 ⟨6, 511, 1, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04490. -/
noncomputable def v04490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys511
    EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid 24 ⟨6, 511, 1, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04491. -/
noncomputable def v04491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys511
    EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid 25 ⟨6, 511, 1, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04492. -/
noncomputable def v04492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 0 ⟨6, 633, 0, 0, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04493. -/
noncomputable def v04493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 1 ⟨6, 633, 0, 0, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04494. -/
noncomputable def v04494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 2 ⟨6, 633, 0, 0, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04495. -/
noncomputable def v04495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 3 ⟨6, 633, 0, 0, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04496. -/
noncomputable def v04496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 4 ⟨6, 633, 0, 0, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04497. -/
noncomputable def v04497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 5 ⟨6, 633, 0, 3, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04498. -/
noncomputable def v04498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 6 ⟨6, 633, 0, 3, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04499. -/
noncomputable def v04499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 7 ⟨6, 633, 0, 3, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04500. -/
noncomputable def v04500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 8 ⟨6, 633, 0, 3, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04501. -/
noncomputable def v04501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 9 ⟨6, 633, 0, 3, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04502. -/
noncomputable def v04502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 10 ⟨6, 633, 0, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04503. -/
noncomputable def v04503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 11 ⟨6, 633, 0, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04504. -/
noncomputable def v04504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 12 ⟨6, 633, 0, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04505. -/
noncomputable def v04505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 13 ⟨6, 633, 0, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04506. -/
noncomputable def v04506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 14 ⟨6, 633, 0, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04507. -/
noncomputable def v04507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 15 ⟨6, 633, 0, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04508. -/
noncomputable def v04508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 16 ⟨6, 633, 0, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04509. -/
noncomputable def v04509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 17 ⟨6, 633, 0, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04510. -/
noncomputable def v04510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 18 ⟨6, 633, 0, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04511. -/
noncomputable def v04511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 19 ⟨6, 633, 0, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04512. -/
noncomputable def v04512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 20 ⟨6, 633, 0, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04513. -/
noncomputable def v04513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 21 ⟨6, 633, 0, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04514. -/
noncomputable def v04514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 22 ⟨6, 633, 3, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04515. -/
noncomputable def v04515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 23 ⟨6, 633, 3, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04516. -/
noncomputable def v04516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 24 ⟨6, 633, 3, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04517. -/
noncomputable def v04517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 25 ⟨6, 633, 3, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04518. -/
noncomputable def v04518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 26 ⟨6, 633, 3, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04519. -/
noncomputable def v04519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 27 ⟨6, 633, 3, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04520. -/
noncomputable def v04520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 28 ⟨6, 633, 3, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04521. -/
noncomputable def v04521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 29 ⟨6, 633, 3, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04522. -/
noncomputable def v04522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 30 ⟨6, 633, 3, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04523. -/
noncomputable def v04523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 31 ⟨6, 633, 3, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04524. -/
noncomputable def v04524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 32 ⟨6, 633, 3, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04525. -/
noncomputable def v04525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 33 ⟨6, 633, 3, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04526. -/
noncomputable def v04526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 34 ⟨6, 633, 3, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04527. -/
noncomputable def v04527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 35 ⟨6, 633, 3, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04528. -/
noncomputable def v04528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 36 ⟨6, 633, 3, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04529. -/
noncomputable def v04529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 37 ⟨6, 633, 3, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04530. -/
noncomputable def v04530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 38 ⟨6, 633, 3, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04531. -/
noncomputable def v04531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 39 ⟨6, 633, 3, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04532. -/
noncomputable def v04532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 40 ⟨6, 633, 3, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04533. -/
noncomputable def v04533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 41 ⟨6, 633, 3, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04534. -/
noncomputable def v04534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 42 ⟨6, 633, 3, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04535. -/
noncomputable def v04535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 43 ⟨6, 633, 3, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04536. -/
noncomputable def v04536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 44 ⟨6, 633, 3, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04537. -/
noncomputable def v04537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 45 ⟨6, 633, 3, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04538. -/
noncomputable def v04538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 46 ⟨6, 633, 5, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04539. -/
noncomputable def v04539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 47 ⟨6, 633, 5, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04540. -/
noncomputable def v04540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 48 ⟨6, 633, 5, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04541. -/
noncomputable def v04541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 49 ⟨6, 633, 5, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04542. -/
noncomputable def v04542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 50 ⟨6, 633, 5, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04543. -/
noncomputable def v04543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 51 ⟨6, 633, 5, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04544. -/
noncomputable def v04544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 52 ⟨6, 633, 5, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04545. -/
noncomputable def v04545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 53 ⟨6, 633, 5, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04546. -/
noncomputable def v04546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 54 ⟨6, 633, 5, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04547. -/
noncomputable def v04547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 55 ⟨6, 633, 5, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04548. -/
noncomputable def v04548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 56 ⟨6, 633, 5, 6, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04549. -/
noncomputable def v04549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 57 ⟨6, 633, 5, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04550. -/
noncomputable def v04550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 58 ⟨6, 633, 5, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04551. -/
noncomputable def v04551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 59 ⟨6, 633, 5, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04552. -/
noncomputable def v04552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 60 ⟨6, 633, 5, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04553. -/
noncomputable def v04553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 61 ⟨6, 633, 5, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04554. -/
noncomputable def v04554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 62 ⟨6, 633, 5, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04555. -/
noncomputable def v04555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 63 ⟨6, 633, 9, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04556. -/
noncomputable def v04556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 64 ⟨6, 633, 9, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04557. -/
noncomputable def v04557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 65 ⟨6, 633, 9, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04558. -/
noncomputable def v04558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 66 ⟨6, 633, 9, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04559. -/
noncomputable def v04559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys633
    EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid 67 ⟨6, 633, 9, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04560. -/
noncomputable def v04560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 0 ⟨6, 635, 0, 0, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04561. -/
noncomputable def v04561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 1 ⟨6, 635, 0, 0, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04562. -/
noncomputable def v04562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 2 ⟨6, 635, 0, 0, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04563. -/
noncomputable def v04563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 3 ⟨6, 635, 0, 0, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04564. -/
noncomputable def v04564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 4 ⟨6, 635, 0, 0, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04565. -/
noncomputable def v04565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 5 ⟨6, 635, 0, 0, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04566. -/
noncomputable def v04566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 6 ⟨6, 635, 0, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04567. -/
noncomputable def v04567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 7 ⟨6, 635, 0, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04568. -/
noncomputable def v04568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 8 ⟨6, 635, 0, 1, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04569. -/
noncomputable def v04569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 9 ⟨6, 635, 0, 1, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04570. -/
noncomputable def v04570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 10 ⟨6, 635, 0, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04571. -/
noncomputable def v04571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 11 ⟨6, 635, 0, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04572. -/
noncomputable def v04572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 12 ⟨6, 635, 0, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04573. -/
noncomputable def v04573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 13 ⟨6, 635, 0, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04574. -/
noncomputable def v04574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 14 ⟨6, 635, 0, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04575. -/
noncomputable def v04575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 15 ⟨6, 635, 0, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04576. -/
noncomputable def v04576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 16 ⟨6, 635, 0, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04577. -/
noncomputable def v04577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 17 ⟨6, 635, 0, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04578. -/
noncomputable def v04578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 18 ⟨6, 635, 0, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04579. -/
noncomputable def v04579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 19 ⟨6, 635, 0, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04580. -/
noncomputable def v04580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 20 ⟨6, 635, 0, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04581. -/
noncomputable def v04581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 21 ⟨6, 635, 0, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04582. -/
noncomputable def v04582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 22 ⟨6, 635, 0, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04583. -/
noncomputable def v04583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 23 ⟨6, 635, 0, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04584. -/
noncomputable def v04584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 24 ⟨6, 635, 0, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04585. -/
noncomputable def v04585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 25 ⟨6, 635, 0, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04586. -/
noncomputable def v04586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 26 ⟨6, 635, 0, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04587. -/
noncomputable def v04587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 27 ⟨6, 635, 0, 6, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04588. -/
noncomputable def v04588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 28 ⟨6, 635, 0, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04589. -/
noncomputable def v04589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 29 ⟨6, 635, 0, 6, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04590. -/
noncomputable def v04590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 30 ⟨6, 635, 0, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04591. -/
noncomputable def v04591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 31 ⟨6, 635, 0, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04592. -/
noncomputable def v04592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 32 ⟨6, 635, 0, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04593. -/
noncomputable def v04593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 33 ⟨6, 635, 0, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04594. -/
noncomputable def v04594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 34 ⟨6, 635, 0, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04595. -/
noncomputable def v04595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 35 ⟨6, 635, 0, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04596. -/
noncomputable def v04596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 36 ⟨6, 635, 3, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04597. -/
noncomputable def v04597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 37 ⟨6, 635, 3, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04598. -/
noncomputable def v04598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 38 ⟨6, 635, 3, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04599. -/
noncomputable def v04599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 39 ⟨6, 635, 3, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04600. -/
noncomputable def v04600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 40 ⟨6, 635, 3, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04601. -/
noncomputable def v04601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 41 ⟨6, 635, 3, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04602. -/
noncomputable def v04602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 42 ⟨6, 635, 3, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04603. -/
noncomputable def v04603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 43 ⟨6, 635, 3, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04604. -/
noncomputable def v04604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 44 ⟨6, 635, 3, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04605. -/
noncomputable def v04605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 45 ⟨6, 635, 3, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04606. -/
noncomputable def v04606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 46 ⟨6, 635, 3, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04607. -/
noncomputable def v04607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 47 ⟨6, 635, 3, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04608. -/
noncomputable def v04608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 48 ⟨6, 635, 3, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04609. -/
noncomputable def v04609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 49 ⟨6, 635, 3, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04610. -/
noncomputable def v04610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 50 ⟨6, 635, 3, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04611. -/
noncomputable def v04611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 51 ⟨6, 635, 3, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04612. -/
noncomputable def v04612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 52 ⟨6, 635, 3, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04613. -/
noncomputable def v04613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 53 ⟨6, 635, 3, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04614. -/
noncomputable def v04614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 54 ⟨6, 635, 3, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04615. -/
noncomputable def v04615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 55 ⟨6, 635, 3, 6, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04616. -/
noncomputable def v04616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 56 ⟨6, 635, 3, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04617. -/
noncomputable def v04617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 57 ⟨6, 635, 3, 6, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04618. -/
noncomputable def v04618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 58 ⟨6, 635, 3, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04619. -/
noncomputable def v04619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 59 ⟨6, 635, 3, 6, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04620. -/
noncomputable def v04620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 60 ⟨6, 635, 5, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04621. -/
noncomputable def v04621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 61 ⟨6, 635, 5, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04622. -/
noncomputable def v04622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 62 ⟨6, 635, 5, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04623. -/
noncomputable def v04623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 63 ⟨6, 635, 5, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04624. -/
noncomputable def v04624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 64 ⟨6, 635, 5, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04625. -/
noncomputable def v04625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 65 ⟨6, 635, 5, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04626. -/
noncomputable def v04626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 66 ⟨6, 635, 5, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04627. -/
noncomputable def v04627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 67 ⟨6, 635, 5, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04628. -/
noncomputable def v04628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 68 ⟨6, 635, 5, 6, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04629. -/
noncomputable def v04629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 69 ⟨6, 635, 5, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04630. -/
noncomputable def v04630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 70 ⟨6, 635, 5, 6, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04631. -/
noncomputable def v04631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 71 ⟨6, 635, 6, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04632. -/
noncomputable def v04632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 72 ⟨6, 635, 6, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04633. -/
noncomputable def v04633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 73 ⟨6, 635, 6, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04634. -/
noncomputable def v04634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 74 ⟨6, 635, 6, 6, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04635. -/
noncomputable def v04635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 75 ⟨6, 635, 6, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04636. -/
noncomputable def v04636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 76 ⟨6, 635, 6, 6, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04637. -/
noncomputable def v04637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 77 ⟨6, 635, 6, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04638. -/
noncomputable def v04638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 78 ⟨6, 635, 6, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04639. -/
noncomputable def v04639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 79 ⟨6, 635, 6, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04640. -/
noncomputable def v04640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 80 ⟨6, 635, 6, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04641. -/
noncomputable def v04641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys635
    EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid 81 ⟨6, 635, 6, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04642. -/
noncomputable def v04642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 0 ⟨6, 639, 0, 0, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04643. -/
noncomputable def v04643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 1 ⟨6, 639, 0, 0, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04644. -/
noncomputable def v04644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 2 ⟨6, 639, 0, 0, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04645. -/
noncomputable def v04645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 3 ⟨6, 639, 0, 0, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04646. -/
noncomputable def v04646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 4 ⟨6, 639, 0, 0, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04647. -/
noncomputable def v04647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 5 ⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04648. -/
noncomputable def v04648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 6 ⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04649. -/
noncomputable def v04649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 7 ⟨6, 639, 0, 1, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04650. -/
noncomputable def v04650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 8 ⟨6, 639, 0, 1, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04651. -/
noncomputable def v04651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 9 ⟨6, 639, 0, 1, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04652. -/
noncomputable def v04652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 10 ⟨6, 639, 0, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04653. -/
noncomputable def v04653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 11 ⟨6, 639, 0, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04654. -/
noncomputable def v04654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 12 ⟨6, 639, 0, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04655. -/
noncomputable def v04655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 13 ⟨6, 639, 0, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04656. -/
noncomputable def v04656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 14 ⟨6, 639, 0, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04657. -/
noncomputable def v04657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 15 ⟨6, 639, 0, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04658. -/
noncomputable def v04658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 16 ⟨6, 639, 0, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04659. -/
noncomputable def v04659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 17 ⟨6, 639, 0, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04660. -/
noncomputable def v04660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 18 ⟨6, 639, 0, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04661. -/
noncomputable def v04661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 19 ⟨6, 639, 0, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04662. -/
noncomputable def v04662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 20 ⟨6, 639, 0, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04663. -/
noncomputable def v04663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 21 ⟨6, 639, 0, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04664. -/
noncomputable def v04664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 22 ⟨6, 639, 0, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04665. -/
noncomputable def v04665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 23 ⟨6, 639, 0, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04666. -/
noncomputable def v04666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 24 ⟨6, 639, 0, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04667. -/
noncomputable def v04667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 25 ⟨6, 639, 0, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04668. -/
noncomputable def v04668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 26 ⟨6, 639, 0, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04669. -/
noncomputable def v04669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 27 ⟨6, 639, 3, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04670. -/
noncomputable def v04670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 28 ⟨6, 639, 3, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04671. -/
noncomputable def v04671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 29 ⟨6, 639, 3, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04672. -/
noncomputable def v04672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 30 ⟨6, 639, 3, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04673. -/
noncomputable def v04673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 31 ⟨6, 639, 3, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04674. -/
noncomputable def v04674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 32 ⟨6, 639, 3, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04675. -/
noncomputable def v04675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 33 ⟨6, 639, 3, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04676. -/
noncomputable def v04676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 34 ⟨6, 639, 3, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04677. -/
noncomputable def v04677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 35 ⟨6, 639, 3, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04678. -/
noncomputable def v04678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 36 ⟨6, 639, 3, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04679. -/
noncomputable def v04679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 37 ⟨6, 639, 3, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04680. -/
noncomputable def v04680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 38 ⟨6, 639, 3, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04681. -/
noncomputable def v04681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 39 ⟨6, 639, 3, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04682. -/
noncomputable def v04682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 40 ⟨6, 639, 3, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04683. -/
noncomputable def v04683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 41 ⟨6, 639, 3, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04684. -/
noncomputable def v04684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 42 ⟨6, 639, 5, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04685. -/
noncomputable def v04685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 43 ⟨6, 639, 5, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04686. -/
noncomputable def v04686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 44 ⟨6, 639, 5, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04687. -/
noncomputable def v04687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 45 ⟨6, 639, 5, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04688. -/
noncomputable def v04688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 46 ⟨6, 639, 5, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04689. -/
noncomputable def v04689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 47 ⟨6, 639, 5, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04690. -/
noncomputable def v04690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 48 ⟨6, 639, 5, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04691. -/
noncomputable def v04691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 49 ⟨6, 639, 5, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04692. -/
noncomputable def v04692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 50 ⟨6, 639, 5, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04693. -/
noncomputable def v04693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys639
    EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid 51 ⟨6, 639, 5, 6, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04694. -/
noncomputable def v04694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 0 ⟨6, 659, 0, 0, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04695. -/
noncomputable def v04695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 1 ⟨6, 659, 0, 0, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04696. -/
noncomputable def v04696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 2 ⟨6, 659, 0, 0, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04697. -/
noncomputable def v04697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 3 ⟨6, 659, 0, 0, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04698. -/
noncomputable def v04698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 4 ⟨6, 659, 0, 0, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04699. -/
noncomputable def v04699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 5 ⟨6, 659, 0, 0, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04700. -/
noncomputable def v04700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 6 ⟨6, 659, 0, 0, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04701. -/
noncomputable def v04701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 7 ⟨6, 659, 0, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04702. -/
noncomputable def v04702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 8 ⟨6, 659, 0, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04703. -/
noncomputable def v04703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 9 ⟨6, 659, 0, 1, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04704. -/
noncomputable def v04704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 10 ⟨6, 659, 0, 1, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04705. -/
noncomputable def v04705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 11 ⟨6, 659, 0, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04706. -/
noncomputable def v04706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 12 ⟨6, 659, 0, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04707. -/
noncomputable def v04707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 13 ⟨6, 659, 0, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04708. -/
noncomputable def v04708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 14 ⟨6, 659, 0, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04709. -/
noncomputable def v04709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 15 ⟨6, 659, 0, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04710. -/
noncomputable def v04710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 16 ⟨6, 659, 0, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04711. -/
noncomputable def v04711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 17 ⟨6, 659, 0, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04712. -/
noncomputable def v04712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 18 ⟨6, 659, 0, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04713. -/
noncomputable def v04713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 19 ⟨6, 659, 0, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04714. -/
noncomputable def v04714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 20 ⟨6, 659, 0, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04715. -/
noncomputable def v04715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 21 ⟨6, 659, 0, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04716. -/
noncomputable def v04716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 22 ⟨6, 659, 0, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04717. -/
noncomputable def v04717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 23 ⟨6, 659, 0, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04718. -/
noncomputable def v04718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 24 ⟨6, 659, 0, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04719. -/
noncomputable def v04719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 25 ⟨6, 659, 0, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04720. -/
noncomputable def v04720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 26 ⟨6, 659, 0, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04721. -/
noncomputable def v04721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 27 ⟨6, 659, 0, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04722. -/
noncomputable def v04722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 28 ⟨6, 659, 0, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04723. -/
noncomputable def v04723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 29 ⟨6, 659, 0, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04724. -/
noncomputable def v04724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 30 ⟨6, 659, 0, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04725. -/
noncomputable def v04725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 31 ⟨6, 659, 0, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04726. -/
noncomputable def v04726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 32 ⟨6, 659, 0, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04727. -/
noncomputable def v04727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 33 ⟨6, 659, 4, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04728. -/
noncomputable def v04728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 34 ⟨6, 659, 4, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04729. -/
noncomputable def v04729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 35 ⟨6, 659, 4, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04730. -/
noncomputable def v04730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 36 ⟨6, 659, 4, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04731. -/
noncomputable def v04731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 37 ⟨6, 659, 4, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04732. -/
noncomputable def v04732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 38 ⟨6, 659, 4, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04733. -/
noncomputable def v04733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 39 ⟨6, 659, 4, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04734. -/
noncomputable def v04734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 40 ⟨6, 659, 4, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04735. -/
noncomputable def v04735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 41 ⟨6, 659, 4, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04736. -/
noncomputable def v04736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 42 ⟨6, 659, 4, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04737. -/
noncomputable def v04737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 43 ⟨6, 659, 4, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04738. -/
noncomputable def v04738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 44 ⟨6, 659, 4, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04739. -/
noncomputable def v04739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 45 ⟨6, 659, 7, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04740. -/
noncomputable def v04740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 46 ⟨6, 659, 7, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04741. -/
noncomputable def v04741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 47 ⟨6, 659, 7, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04742. -/
noncomputable def v04742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 48 ⟨6, 659, 7, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04743. -/
noncomputable def v04743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 49 ⟨6, 659, 7, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04744. -/
noncomputable def v04744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 50 ⟨6, 659, 7, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04745. -/
noncomputable def v04745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 51 ⟨6, 659, 7, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04746. -/
noncomputable def v04746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 52 ⟨6, 659, 7, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04747. -/
noncomputable def v04747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 53 ⟨6, 659, 7, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04748. -/
noncomputable def v04748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 54 ⟨6, 659, 7, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04749. -/
noncomputable def v04749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 55 ⟨6, 659, 7, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04750. -/
noncomputable def v04750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys659
    EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid 56 ⟨6, 659, 7, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04751. -/
noncomputable def v04751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 0 ⟨6, 663, 0, 0, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04752. -/
noncomputable def v04752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 1 ⟨6, 663, 0, 0, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04753. -/
noncomputable def v04753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 2 ⟨6, 663, 0, 0, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04754. -/
noncomputable def v04754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 3 ⟨6, 663, 0, 0, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04755. -/
noncomputable def v04755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 4 ⟨6, 663, 0, 0, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04756. -/
noncomputable def v04756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 5 ⟨6, 663, 0, 0, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04757. -/
noncomputable def v04757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 6 ⟨6, 663, 0, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04758. -/
noncomputable def v04758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 7 ⟨6, 663, 0, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04759. -/
noncomputable def v04759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 8 ⟨6, 663, 0, 1, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04760. -/
noncomputable def v04760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 9 ⟨6, 663, 0, 1, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04761. -/
noncomputable def v04761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 10 ⟨6, 663, 0, 1, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04762. -/
noncomputable def v04762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 11 ⟨6, 663, 0, 1, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04763. -/
noncomputable def v04763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 12 ⟨6, 663, 0, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04764. -/
noncomputable def v04764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 13 ⟨6, 663, 0, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04765. -/
noncomputable def v04765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 14 ⟨6, 663, 0, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04766. -/
noncomputable def v04766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 15 ⟨6, 663, 0, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04767. -/
noncomputable def v04767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 16 ⟨6, 663, 0, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04768. -/
noncomputable def v04768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 17 ⟨6, 663, 0, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04769. -/
noncomputable def v04769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 18 ⟨6, 663, 0, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04770. -/
noncomputable def v04770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 19 ⟨6, 663, 0, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04771. -/
noncomputable def v04771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 20 ⟨6, 663, 0, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04772. -/
noncomputable def v04772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 21 ⟨6, 663, 0, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04773. -/
noncomputable def v04773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 22 ⟨6, 663, 0, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04774. -/
noncomputable def v04774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 23 ⟨6, 663, 0, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04775. -/
noncomputable def v04775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 24 ⟨6, 663, 0, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04776. -/
noncomputable def v04776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 25 ⟨6, 663, 0, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04777. -/
noncomputable def v04777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 26 ⟨6, 663, 0, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04778. -/
noncomputable def v04778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 27 ⟨6, 663, 0, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04779. -/
noncomputable def v04779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 28 ⟨6, 663, 0, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04780. -/
noncomputable def v04780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 29 ⟨6, 663, 0, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04781. -/
noncomputable def v04781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 30 ⟨6, 663, 0, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04782. -/
noncomputable def v04782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 31 ⟨6, 663, 1, 1, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04783. -/
noncomputable def v04783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 32 ⟨6, 663, 1, 1, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04784. -/
noncomputable def v04784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 33 ⟨6, 663, 1, 1, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04785. -/
noncomputable def v04785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 34 ⟨6, 663, 1, 1, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04786. -/
noncomputable def v04786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 35 ⟨6, 663, 1, 1, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04787. -/
noncomputable def v04787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 36 ⟨6, 663, 1, 1, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04788. -/
noncomputable def v04788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 37 ⟨6, 663, 1, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04789. -/
noncomputable def v04789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 38 ⟨6, 663, 1, 2, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04790. -/
noncomputable def v04790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 39 ⟨6, 663, 1, 2, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04791. -/
noncomputable def v04791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 40 ⟨6, 663, 1, 2, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04792. -/
noncomputable def v04792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 41 ⟨6, 663, 1, 2, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04793. -/
noncomputable def v04793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 42 ⟨6, 663, 1, 2, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04794. -/
noncomputable def v04794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 43 ⟨6, 663, 1, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04795. -/
noncomputable def v04795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 44 ⟨6, 663, 1, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04796. -/
noncomputable def v04796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 45 ⟨6, 663, 1, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04797. -/
noncomputable def v04797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 46 ⟨6, 663, 1, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04798. -/
noncomputable def v04798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 47 ⟨6, 663, 1, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04799. -/
noncomputable def v04799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 48 ⟨6, 663, 1, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04800. -/
noncomputable def v04800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 49 ⟨6, 663, 1, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04801. -/
noncomputable def v04801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 50 ⟨6, 663, 1, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04802. -/
noncomputable def v04802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 51 ⟨6, 663, 1, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04803. -/
noncomputable def v04803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 52 ⟨6, 663, 1, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04804. -/
noncomputable def v04804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 53 ⟨6, 663, 1, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04805. -/
noncomputable def v04805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 54 ⟨6, 663, 1, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04806. -/
noncomputable def v04806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 55 ⟨6, 663, 1, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04807. -/
noncomputable def v04807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 56 ⟨6, 663, 1, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04808. -/
noncomputable def v04808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 57 ⟨6, 663, 1, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04809. -/
noncomputable def v04809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 58 ⟨6, 663, 1, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04810. -/
noncomputable def v04810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 59 ⟨6, 663, 1, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04811. -/
noncomputable def v04811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 60 ⟨6, 663, 1, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04812. -/
noncomputable def v04812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 61 ⟨6, 663, 1, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04813. -/
noncomputable def v04813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 62 ⟨6, 663, 1, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04814. -/
noncomputable def v04814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 63 ⟨6, 663, 1, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04815. -/
noncomputable def v04815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 64 ⟨6, 663, 1, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04816. -/
noncomputable def v04816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 65 ⟨6, 663, 4, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04817. -/
noncomputable def v04817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 66 ⟨6, 663, 4, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04818. -/
noncomputable def v04818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 67 ⟨6, 663, 4, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04819. -/
noncomputable def v04819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 68 ⟨6, 663, 4, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04820. -/
noncomputable def v04820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 69 ⟨6, 663, 4, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04821. -/
noncomputable def v04821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 70 ⟨6, 663, 4, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04822. -/
noncomputable def v04822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 71 ⟨6, 663, 4, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04823. -/
noncomputable def v04823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 72 ⟨6, 663, 4, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04824. -/
noncomputable def v04824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 73 ⟨6, 663, 4, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04825. -/
noncomputable def v04825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 74 ⟨6, 663, 4, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04826. -/
noncomputable def v04826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 75 ⟨6, 663, 4, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04827. -/
noncomputable def v04827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 76 ⟨6, 663, 4, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04828. -/
noncomputable def v04828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 77 ⟨6, 663, 4, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04829. -/
noncomputable def v04829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 78 ⟨6, 663, 4, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04830. -/
noncomputable def v04830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 79 ⟨6, 663, 4, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04831. -/
noncomputable def v04831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 80 ⟨6, 663, 4, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04832. -/
noncomputable def v04832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 81 ⟨6, 663, 4, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04833. -/
noncomputable def v04833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 82 ⟨6, 663, 4, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04834. -/
noncomputable def v04834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 83 ⟨6, 663, 7, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04835. -/
noncomputable def v04835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 84 ⟨6, 663, 7, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04836. -/
noncomputable def v04836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 85 ⟨6, 663, 7, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04837. -/
noncomputable def v04837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 86 ⟨6, 663, 7, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04838. -/
noncomputable def v04838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 87 ⟨6, 663, 7, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04839. -/
noncomputable def v04839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 88 ⟨6, 663, 7, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04840. -/
noncomputable def v04840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 89 ⟨6, 663, 7, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04841. -/
noncomputable def v04841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 90 ⟨6, 663, 7, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04842. -/
noncomputable def v04842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 91 ⟨6, 663, 7, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04843. -/
noncomputable def v04843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 92 ⟨6, 663, 7, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04844. -/
noncomputable def v04844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 93 ⟨6, 663, 7, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04845. -/
noncomputable def v04845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 94 ⟨6, 663, 7, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04846. -/
noncomputable def v04846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 95 ⟨6, 663, 9, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04847. -/
noncomputable def v04847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 96 ⟨6, 663, 9, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04848. -/
noncomputable def v04848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 97 ⟨6, 663, 9, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04849. -/
noncomputable def v04849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 98 ⟨6, 663, 9, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04850. -/
noncomputable def v04850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 99 ⟨6, 663, 9, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04851. -/
noncomputable def v04851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys663
    EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid 100 ⟨6, 663, 9, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04852. -/
noncomputable def v04852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 0 ⟨6, 671, 0, 0, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04853. -/
noncomputable def v04853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 1 ⟨6, 671, 0, 0, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04854. -/
noncomputable def v04854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 2 ⟨6, 671, 0, 0, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04855. -/
noncomputable def v04855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 3 ⟨6, 671, 0, 0, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04856. -/
noncomputable def v04856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 4 ⟨6, 671, 0, 0, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04857. -/
noncomputable def v04857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 5 ⟨6, 671, 0, 0, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04858. -/
noncomputable def v04858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 6 ⟨6, 671, 0, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04859. -/
noncomputable def v04859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 7 ⟨6, 671, 0, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04860. -/
noncomputable def v04860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 8 ⟨6, 671, 0, 1, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04861. -/
noncomputable def v04861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 9 ⟨6, 671, 0, 1, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04862. -/
noncomputable def v04862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 10 ⟨6, 671, 0, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04863. -/
noncomputable def v04863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 11 ⟨6, 671, 0, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04864. -/
noncomputable def v04864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 12 ⟨6, 671, 0, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04865. -/
noncomputable def v04865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 13 ⟨6, 671, 0, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04866. -/
noncomputable def v04866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 14 ⟨6, 671, 0, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04867. -/
noncomputable def v04867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 15 ⟨6, 671, 0, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04868. -/
noncomputable def v04868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 16 ⟨6, 671, 0, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04869. -/
noncomputable def v04869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 17 ⟨6, 671, 0, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04870. -/
noncomputable def v04870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 18 ⟨6, 671, 0, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04871. -/
noncomputable def v04871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 19 ⟨6, 671, 0, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04872. -/
noncomputable def v04872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 20 ⟨6, 671, 0, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04873. -/
noncomputable def v04873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 21 ⟨6, 671, 0, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04874. -/
noncomputable def v04874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 22 ⟨6, 671, 0, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04875. -/
noncomputable def v04875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 23 ⟨6, 671, 0, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04876. -/
noncomputable def v04876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 24 ⟨6, 671, 0, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04877. -/
noncomputable def v04877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 25 ⟨6, 671, 0, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04878. -/
noncomputable def v04878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 26 ⟨6, 671, 0, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04879. -/
noncomputable def v04879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 27 ⟨6, 671, 0, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04880. -/
noncomputable def v04880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 28 ⟨6, 671, 0, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04881. -/
noncomputable def v04881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 29 ⟨6, 671, 0, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04882. -/
noncomputable def v04882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 30 ⟨6, 671, 0, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04883. -/
noncomputable def v04883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 31 ⟨6, 671, 0, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04884. -/
noncomputable def v04884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 32 ⟨6, 671, 0, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04885. -/
noncomputable def v04885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 33 ⟨6, 671, 0, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04886. -/
noncomputable def v04886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 34 ⟨6, 671, 4, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04887. -/
noncomputable def v04887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 35 ⟨6, 671, 4, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04888. -/
noncomputable def v04888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 36 ⟨6, 671, 4, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04889. -/
noncomputable def v04889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 37 ⟨6, 671, 4, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04890. -/
noncomputable def v04890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 38 ⟨6, 671, 4, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04891. -/
noncomputable def v04891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 39 ⟨6, 671, 4, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04892. -/
noncomputable def v04892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 40 ⟨6, 671, 4, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04893. -/
noncomputable def v04893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 41 ⟨6, 671, 4, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04894. -/
noncomputable def v04894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 42 ⟨6, 671, 4, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04895. -/
noncomputable def v04895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 43 ⟨6, 671, 7, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04896. -/
noncomputable def v04896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 44 ⟨6, 671, 7, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04897. -/
noncomputable def v04897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 45 ⟨6, 671, 7, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04898. -/
noncomputable def v04898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 46 ⟨6, 671, 7, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04899. -/
noncomputable def v04899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 47 ⟨6, 671, 7, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04900. -/
noncomputable def v04900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 48 ⟨6, 671, 7, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04901. -/
noncomputable def v04901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 49 ⟨6, 671, 7, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04902. -/
noncomputable def v04902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 50 ⟨6, 671, 7, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04903. -/
noncomputable def v04903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys671
    EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid 51 ⟨6, 671, 7, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04904. -/
noncomputable def v04904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 0 ⟨6, 691, 0, 0, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04905. -/
noncomputable def v04905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 1 ⟨6, 691, 0, 0, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04906. -/
noncomputable def v04906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 2 ⟨6, 691, 0, 0, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04907. -/
noncomputable def v04907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 3 ⟨6, 691, 0, 0, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04908. -/
noncomputable def v04908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 4 ⟨6, 691, 0, 0, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04909. -/
noncomputable def v04909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 5 ⟨6, 691, 0, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04910. -/
noncomputable def v04910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 6 ⟨6, 691, 0, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04911. -/
noncomputable def v04911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 7 ⟨6, 691, 0, 1, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04912. -/
noncomputable def v04912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 8 ⟨6, 691, 0, 1, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04913. -/
noncomputable def v04913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 9 ⟨6, 691, 0, 1, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04914. -/
noncomputable def v04914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 10 ⟨6, 691, 0, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04915. -/
noncomputable def v04915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 11 ⟨6, 691, 0, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04916. -/
noncomputable def v04916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 12 ⟨6, 691, 0, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04917. -/
noncomputable def v04917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 13 ⟨6, 691, 0, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04918. -/
noncomputable def v04918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 14 ⟨6, 691, 0, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04919. -/
noncomputable def v04919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 15 ⟨6, 691, 0, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04920. -/
noncomputable def v04920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 16 ⟨6, 691, 0, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04921. -/
noncomputable def v04921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 17 ⟨6, 691, 0, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04922. -/
noncomputable def v04922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 18 ⟨6, 691, 0, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04923. -/
noncomputable def v04923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 19 ⟨6, 691, 0, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04924. -/
noncomputable def v04924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 20 ⟨6, 691, 0, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04925. -/
noncomputable def v04925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 21 ⟨6, 691, 0, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04926. -/
noncomputable def v04926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 22 ⟨6, 691, 4, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04927. -/
noncomputable def v04927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 23 ⟨6, 691, 4, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04928. -/
noncomputable def v04928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 24 ⟨6, 691, 4, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04929. -/
noncomputable def v04929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 25 ⟨6, 691, 4, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04930. -/
noncomputable def v04930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 26 ⟨6, 691, 4, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04931. -/
noncomputable def v04931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 27 ⟨6, 691, 4, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04932. -/
noncomputable def v04932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 28 ⟨6, 691, 4, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04933. -/
noncomputable def v04933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 29 ⟨6, 691, 4, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04934. -/
noncomputable def v04934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 30 ⟨6, 691, 4, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04935. -/
noncomputable def v04935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys691
    EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid 31 ⟨6, 691, 4, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04936. -/
noncomputable def v04936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 0 ⟨6, 692, 2, 2, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04937. -/
noncomputable def v04937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 1 ⟨6, 692, 2, 2, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04938. -/
noncomputable def v04938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 2 ⟨6, 692, 2, 2, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04939. -/
noncomputable def v04939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 3 ⟨6, 692, 2, 2, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04940. -/
noncomputable def v04940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 4 ⟨6, 692, 2, 2, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04941. -/
noncomputable def v04941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 5 ⟨6, 692, 2, 2, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04942. -/
noncomputable def v04942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 6 ⟨6, 692, 2, 2, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04943. -/
noncomputable def v04943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 7 ⟨6, 692, 2, 4, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04944. -/
noncomputable def v04944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 8 ⟨6, 692, 2, 4, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04945. -/
noncomputable def v04945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 9 ⟨6, 692, 2, 4, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04946. -/
noncomputable def v04946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 10 ⟨6, 692, 2, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04947. -/
noncomputable def v04947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 11 ⟨6, 692, 2, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04948. -/
noncomputable def v04948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 12 ⟨6, 692, 2, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04949. -/
noncomputable def v04949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 13 ⟨6, 692, 2, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04950. -/
noncomputable def v04950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 14 ⟨6, 692, 2, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04951. -/
noncomputable def v04951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 15 ⟨6, 692, 2, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04952. -/
noncomputable def v04952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 16 ⟨6, 692, 2, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04953. -/
noncomputable def v04953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 17 ⟨6, 692, 2, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04954. -/
noncomputable def v04954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 18 ⟨6, 692, 2, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04955. -/
noncomputable def v04955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 19 ⟨6, 692, 2, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04956. -/
noncomputable def v04956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 20 ⟨6, 692, 2, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04957. -/
noncomputable def v04957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 21 ⟨6, 692, 2, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04958. -/
noncomputable def v04958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 22 ⟨6, 692, 2, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04959. -/
noncomputable def v04959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 23 ⟨6, 692, 2, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04960. -/
noncomputable def v04960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 24 ⟨6, 692, 2, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04961. -/
noncomputable def v04961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 25 ⟨6, 692, 2, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04962. -/
noncomputable def v04962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 26 ⟨6, 692, 2, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04963. -/
noncomputable def v04963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 27 ⟨6, 692, 2, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04964. -/
noncomputable def v04964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 28 ⟨6, 692, 2, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04965. -/
noncomputable def v04965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 29 ⟨6, 692, 2, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04966. -/
noncomputable def v04966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 30 ⟨6, 692, 2, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04967. -/
noncomputable def v04967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 31 ⟨6, 692, 2, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04968. -/
noncomputable def v04968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 32 ⟨6, 692, 4, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04969. -/
noncomputable def v04969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 33 ⟨6, 692, 4, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04970. -/
noncomputable def v04970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 34 ⟨6, 692, 4, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04971. -/
noncomputable def v04971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 35 ⟨6, 692, 4, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04972. -/
noncomputable def v04972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 36 ⟨6, 692, 4, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04973. -/
noncomputable def v04973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 37 ⟨6, 692, 4, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04974. -/
noncomputable def v04974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 38 ⟨6, 692, 4, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04975. -/
noncomputable def v04975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 39 ⟨6, 692, 4, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04976. -/
noncomputable def v04976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 40 ⟨6, 692, 4, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04977. -/
noncomputable def v04977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 41 ⟨6, 692, 4, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04978. -/
noncomputable def v04978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 42 ⟨6, 692, 4, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04979. -/
noncomputable def v04979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 43 ⟨6, 692, 4, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04980. -/
noncomputable def v04980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 44 ⟨6, 692, 4, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04981. -/
noncomputable def v04981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 45 ⟨6, 692, 4, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04982. -/
noncomputable def v04982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 46 ⟨6, 692, 4, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04983. -/
noncomputable def v04983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 47 ⟨6, 692, 4, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04984. -/
noncomputable def v04984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 48 ⟨6, 692, 4, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04985. -/
noncomputable def v04985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 49 ⟨6, 692, 4, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04986. -/
noncomputable def v04986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 50 ⟨6, 692, 9, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04987. -/
noncomputable def v04987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 51 ⟨6, 692, 9, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04988. -/
noncomputable def v04988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 52 ⟨6, 692, 9, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04989. -/
noncomputable def v04989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys692
    EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid 53 ⟨6, 692, 9, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 04990. -/
noncomputable def v04990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 0 ⟨6, 693, 0, 0, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04991. -/
noncomputable def v04991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 1 ⟨6, 693, 0, 0, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04992. -/
noncomputable def v04992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 2 ⟨6, 693, 0, 0, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04993. -/
noncomputable def v04993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 3 ⟨6, 693, 0, 0, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04994. -/
noncomputable def v04994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 4 ⟨6, 693, 0, 2, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04995. -/
noncomputable def v04995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 5 ⟨6, 693, 0, 2, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04996. -/
noncomputable def v04996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 6 ⟨6, 693, 0, 2, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04997. -/
noncomputable def v04997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 7 ⟨6, 693, 0, 2, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04998. -/
noncomputable def v04998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 8 ⟨6, 693, 0, 2, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 04999. -/
noncomputable def v04999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 9 ⟨6, 693, 0, 2, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05000. -/
noncomputable def v05000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 10 ⟨6, 693, 0, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05001. -/
noncomputable def v05001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 11 ⟨6, 693, 0, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05002. -/
noncomputable def v05002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 12 ⟨6, 693, 0, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05003. -/
noncomputable def v05003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 13 ⟨6, 693, 0, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05004. -/
noncomputable def v05004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 14 ⟨6, 693, 0, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05005. -/
noncomputable def v05005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 15 ⟨6, 693, 0, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05006. -/
noncomputable def v05006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 16 ⟨6, 693, 0, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05007. -/
noncomputable def v05007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 17 ⟨6, 693, 0, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05008. -/
noncomputable def v05008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 18 ⟨6, 693, 0, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05009. -/
noncomputable def v05009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 19 ⟨6, 693, 0, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05010. -/
noncomputable def v05010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 20 ⟨6, 693, 0, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05011. -/
noncomputable def v05011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 21 ⟨6, 693, 0, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05012. -/
noncomputable def v05012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 22 ⟨6, 693, 2, 2, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05013. -/
noncomputable def v05013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 23 ⟨6, 693, 2, 2, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05014. -/
noncomputable def v05014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 24 ⟨6, 693, 2, 2, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05015. -/
noncomputable def v05015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 25 ⟨6, 693, 2, 2, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05016. -/
noncomputable def v05016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 26 ⟨6, 693, 2, 2, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05017. -/
noncomputable def v05017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 27 ⟨6, 693, 2, 2, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05018. -/
noncomputable def v05018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 28 ⟨6, 693, 2, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05019. -/
noncomputable def v05019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 29 ⟨6, 693, 2, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05020. -/
noncomputable def v05020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 30 ⟨6, 693, 2, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05021. -/
noncomputable def v05021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 31 ⟨6, 693, 2, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05022. -/
noncomputable def v05022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 32 ⟨6, 693, 2, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05023. -/
noncomputable def v05023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 33 ⟨6, 693, 2, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05024. -/
noncomputable def v05024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 34 ⟨6, 693, 2, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05025. -/
noncomputable def v05025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 35 ⟨6, 693, 2, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05026. -/
noncomputable def v05026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 36 ⟨6, 693, 2, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05027. -/
noncomputable def v05027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 37 ⟨6, 693, 2, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05028. -/
noncomputable def v05028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 38 ⟨6, 693, 2, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05029. -/
noncomputable def v05029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 39 ⟨6, 693, 2, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05030. -/
noncomputable def v05030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 40 ⟨6, 693, 2, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05031. -/
noncomputable def v05031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 41 ⟨6, 693, 2, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05032. -/
noncomputable def v05032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 42 ⟨6, 693, 2, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05033. -/
noncomputable def v05033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 43 ⟨6, 693, 2, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05034. -/
noncomputable def v05034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 44 ⟨6, 693, 2, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05035. -/
noncomputable def v05035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 45 ⟨6, 693, 2, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05036. -/
noncomputable def v05036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 46 ⟨6, 693, 2, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05037. -/
noncomputable def v05037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 47 ⟨6, 693, 2, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05038. -/
noncomputable def v05038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 48 ⟨6, 693, 2, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05039. -/
noncomputable def v05039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 49 ⟨6, 693, 2, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05040. -/
noncomputable def v05040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 50 ⟨6, 693, 2, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05041. -/
noncomputable def v05041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 51 ⟨6, 693, 2, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05042. -/
noncomputable def v05042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 52 ⟨6, 693, 2, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05043. -/
noncomputable def v05043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 53 ⟨6, 693, 2, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05044. -/
noncomputable def v05044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 54 ⟨6, 693, 4, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05045. -/
noncomputable def v05045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 55 ⟨6, 693, 4, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05046. -/
noncomputable def v05046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 56 ⟨6, 693, 4, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05047. -/
noncomputable def v05047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 57 ⟨6, 693, 4, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05048. -/
noncomputable def v05048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 58 ⟨6, 693, 4, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05049. -/
noncomputable def v05049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 59 ⟨6, 693, 4, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05050. -/
noncomputable def v05050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 60 ⟨6, 693, 4, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05051. -/
noncomputable def v05051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 61 ⟨6, 693, 4, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05052. -/
noncomputable def v05052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 62 ⟨6, 693, 4, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05053. -/
noncomputable def v05053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 63 ⟨6, 693, 4, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05054. -/
noncomputable def v05054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 64 ⟨6, 693, 4, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05055. -/
noncomputable def v05055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 65 ⟨6, 693, 4, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05056. -/
noncomputable def v05056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 66 ⟨6, 693, 4, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05057. -/
noncomputable def v05057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 67 ⟨6, 693, 4, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05058. -/
noncomputable def v05058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 68 ⟨6, 693, 4, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05059. -/
noncomputable def v05059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 69 ⟨6, 693, 4, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05060. -/
noncomputable def v05060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 70 ⟨6, 693, 4, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05061. -/
noncomputable def v05061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 71 ⟨6, 693, 4, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05062. -/
noncomputable def v05062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 72 ⟨6, 693, 9, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05063. -/
noncomputable def v05063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 73 ⟨6, 693, 9, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05064. -/
noncomputable def v05064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 74 ⟨6, 693, 9, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05065. -/
noncomputable def v05065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys693
    EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid 75 ⟨6, 693, 9, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
end EN.Certificate.SharedKeys
