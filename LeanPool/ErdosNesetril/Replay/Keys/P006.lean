/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The verified pattern and serialization equality for canonical key entry 02420. -/
noncomputable def v02420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 0 ⟨5, 207, 0, 0, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02421. -/
noncomputable def v02421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 1 ⟨5, 207, 0, 0, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02422. -/
noncomputable def v02422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 2 ⟨5, 207, 0, 0, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02423. -/
noncomputable def v02423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 3 ⟨5, 207, 0, 0, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02424. -/
noncomputable def v02424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 4 ⟨5, 207, 0, 0, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02425. -/
noncomputable def v02425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 5 ⟨5, 207, 0, 0, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02426. -/
noncomputable def v02426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 6 ⟨5, 207, 0, 0, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02427. -/
noncomputable def v02427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 7 ⟨5, 207, 0, 0, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02428. -/
noncomputable def v02428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 8 ⟨5, 207, 0, 0, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02429. -/
noncomputable def v02429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 9 ⟨5, 207, 0, 0, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02430. -/
noncomputable def v02430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 10 ⟨5, 207, 0, 0, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02431. -/
noncomputable def v02431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 11 ⟨5, 207, 0, 0, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02432. -/
noncomputable def v02432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 12 ⟨5, 207, 0, 0, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02433. -/
noncomputable def v02433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 13 ⟨5, 207, 0, 0, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02434. -/
noncomputable def v02434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 14 ⟨5, 207, 0, 0, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02435. -/
noncomputable def v02435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 15 ⟨5, 207, 0, 0, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02436. -/
noncomputable def v02436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 16 ⟨5, 207, 0, 1, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02437. -/
noncomputable def v02437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 17 ⟨5, 207, 0, 1, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02438. -/
noncomputable def v02438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 18 ⟨5, 207, 0, 1, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02439. -/
noncomputable def v02439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 19 ⟨5, 207, 0, 1, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02440. -/
noncomputable def v02440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 20 ⟨5, 207, 0, 1, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02441. -/
noncomputable def v02441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 21 ⟨5, 207, 0, 1, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02442. -/
noncomputable def v02442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 22 ⟨5, 207, 0, 1, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02443. -/
noncomputable def v02443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 23 ⟨5, 207, 0, 1, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02444. -/
noncomputable def v02444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 24 ⟨5, 207, 0, 1, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02445. -/
noncomputable def v02445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 25 ⟨5, 207, 0, 1, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02446. -/
noncomputable def v02446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 26 ⟨5, 207, 0, 1, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02447. -/
noncomputable def v02447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 27 ⟨5, 207, 0, 1, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02448. -/
noncomputable def v02448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 28 ⟨5, 207, 0, 1, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02449. -/
noncomputable def v02449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 29 ⟨5, 207, 0, 3, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02450. -/
noncomputable def v02450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 30 ⟨5, 207, 0, 3, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02451. -/
noncomputable def v02451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 31 ⟨5, 207, 0, 3, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02452. -/
noncomputable def v02452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 32 ⟨5, 207, 0, 3, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02453. -/
noncomputable def v02453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 33 ⟨5, 207, 0, 3, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02454. -/
noncomputable def v02454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 34 ⟨5, 207, 0, 3, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02455. -/
noncomputable def v02455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 35 ⟨5, 207, 0, 3, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02456. -/
noncomputable def v02456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 36 ⟨5, 207, 0, 3, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02457. -/
noncomputable def v02457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 37 ⟨5, 207, 0, 3, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02458. -/
noncomputable def v02458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 38 ⟨5, 207, 0, 3, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02459. -/
noncomputable def v02459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 39 ⟨5, 207, 0, 3, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02460. -/
noncomputable def v02460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 40 ⟨5, 207, 0, 3, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02461. -/
noncomputable def v02461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 41 ⟨5, 207, 0, 6, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02462. -/
noncomputable def v02462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 42 ⟨5, 207, 0, 6, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02463. -/
noncomputable def v02463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 43 ⟨5, 207, 0, 6, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02464. -/
noncomputable def v02464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 44 ⟨5, 207, 0, 6, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02465. -/
noncomputable def v02465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 45 ⟨5, 207, 0, 6, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02466. -/
noncomputable def v02466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 46 ⟨5, 207, 0, 6, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02467. -/
noncomputable def v02467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 47 ⟨5, 207, 0, 6, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02468. -/
noncomputable def v02468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 48 ⟨5, 207, 0, 6, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02469. -/
noncomputable def v02469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 49 ⟨5, 207, 0, 6, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02470. -/
noncomputable def v02470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 50 ⟨5, 207, 0, 6, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02471. -/
noncomputable def v02471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 51 ⟨5, 207, 0, 6, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02472. -/
noncomputable def v02472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 52 ⟨5, 207, 0, 6, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02473. -/
noncomputable def v02473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 53 ⟨5, 207, 0, 6, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02474. -/
noncomputable def v02474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 54 ⟨5, 207, 0, 6, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02475. -/
noncomputable def v02475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 55 ⟨5, 207, 0, 6, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02476. -/
noncomputable def v02476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 56 ⟨5, 207, 0, 6, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02477. -/
noncomputable def v02477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 57 ⟨5, 207, 0, 7, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02478. -/
noncomputable def v02478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 58 ⟨5, 207, 0, 7, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02479. -/
noncomputable def v02479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 59 ⟨5, 207, 0, 7, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02480. -/
noncomputable def v02480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 60 ⟨5, 207, 0, 7, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02481. -/
noncomputable def v02481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 61 ⟨5, 207, 0, 7, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02482. -/
noncomputable def v02482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 62 ⟨5, 207, 0, 7, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02483. -/
noncomputable def v02483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 63 ⟨5, 207, 0, 7, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02484. -/
noncomputable def v02484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 64 ⟨5, 207, 0, 7, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02485. -/
noncomputable def v02485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 65 ⟨5, 207, 0, 7, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02486. -/
noncomputable def v02486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 66 ⟨5, 207, 0, 7, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02487. -/
noncomputable def v02487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 67 ⟨5, 207, 0, 7, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02488. -/
noncomputable def v02488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 68 ⟨5, 207, 0, 7, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02489. -/
noncomputable def v02489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 69 ⟨5, 207, 0, 7, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02490. -/
noncomputable def v02490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 70 ⟨5, 207, 0, 7, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02491. -/
noncomputable def v02491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 71 ⟨5, 207, 0, 7, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02492. -/
noncomputable def v02492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 72 ⟨5, 207, 0, 7, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02493. -/
noncomputable def v02493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 73 ⟨5, 207, 6, 6, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02494. -/
noncomputable def v02494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 74 ⟨5, 207, 6, 6, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02495. -/
noncomputable def v02495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 75 ⟨5, 207, 6, 6, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02496. -/
noncomputable def v02496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 76 ⟨5, 207, 6, 6, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02497. -/
noncomputable def v02497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 77 ⟨5, 207, 6, 6, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02498. -/
noncomputable def v02498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 78 ⟨5, 207, 6, 6, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02499. -/
noncomputable def v02499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 79 ⟨5, 207, 6, 6, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02500. -/
noncomputable def v02500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 80 ⟨5, 207, 6, 6, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02501. -/
noncomputable def v02501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 81 ⟨5, 207, 6, 6, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02502. -/
noncomputable def v02502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 82 ⟨5, 207, 6, 6, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02503. -/
noncomputable def v02503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 83 ⟨5, 207, 6, 6, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02504. -/
noncomputable def v02504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 84 ⟨5, 207, 6, 6, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02505. -/
noncomputable def v02505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 85 ⟨5, 207, 6, 7, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02506. -/
noncomputable def v02506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 86 ⟨5, 207, 6, 7, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02507. -/
noncomputable def v02507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 87 ⟨5, 207, 6, 7, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02508. -/
noncomputable def v02508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 88 ⟨5, 207, 6, 7, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02509. -/
noncomputable def v02509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 89 ⟨5, 207, 6, 7, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02510. -/
noncomputable def v02510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 90 ⟨5, 207, 6, 7, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02511. -/
noncomputable def v02511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 91 ⟨5, 207, 6, 7, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02512. -/
noncomputable def v02512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys207
    EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid 92 ⟨5, 207, 6, 7, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02513. -/
noncomputable def v02513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 0 ⟨5, 220, 2, 2, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02514. -/
noncomputable def v02514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 1 ⟨5, 220, 2, 2, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02515. -/
noncomputable def v02515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 2 ⟨5, 220, 2, 2, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02516. -/
noncomputable def v02516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 3 ⟨5, 220, 2, 2, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02517. -/
noncomputable def v02517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 4 ⟨5, 220, 2, 2, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02518. -/
noncomputable def v02518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 5 ⟨5, 220, 2, 2, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02519. -/
noncomputable def v02519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 6 ⟨5, 220, 2, 2, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02520. -/
noncomputable def v02520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 7 ⟨5, 220, 2, 2, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02521. -/
noncomputable def v02521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 8 ⟨5, 220, 2, 2, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02522. -/
noncomputable def v02522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 9 ⟨5, 220, 2, 2, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02523. -/
noncomputable def v02523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 10 ⟨5, 220, 2, 2, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02524. -/
noncomputable def v02524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 11 ⟨5, 220, 2, 2, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02525. -/
noncomputable def v02525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 12 ⟨5, 220, 2, 2, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02526. -/
noncomputable def v02526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 13 ⟨5, 220, 2, 3, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02527. -/
noncomputable def v02527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 14 ⟨5, 220, 2, 3, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02528. -/
noncomputable def v02528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 15 ⟨5, 220, 2, 3, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02529. -/
noncomputable def v02529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 16 ⟨5, 220, 2, 3, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02530. -/
noncomputable def v02530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 17 ⟨5, 220, 2, 3, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02531. -/
noncomputable def v02531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 18 ⟨5, 220, 2, 3, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02532. -/
noncomputable def v02532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 19 ⟨5, 220, 2, 3, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02533. -/
noncomputable def v02533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 20 ⟨5, 220, 2, 3, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02534. -/
noncomputable def v02534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 21 ⟨5, 220, 2, 3, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02535. -/
noncomputable def v02535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 22 ⟨5, 220, 2, 3, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02536. -/
noncomputable def v02536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 23 ⟨5, 220, 2, 3, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02537. -/
noncomputable def v02537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 24 ⟨5, 220, 2, 3, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02538. -/
noncomputable def v02538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 25 ⟨5, 220, 2, 3, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02539. -/
noncomputable def v02539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 26 ⟨5, 220, 2, 4, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02540. -/
noncomputable def v02540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 27 ⟨5, 220, 2, 4, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02541. -/
noncomputable def v02541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 28 ⟨5, 220, 2, 4, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02542. -/
noncomputable def v02542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 29 ⟨5, 220, 2, 4, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02543. -/
noncomputable def v02543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 30 ⟨5, 220, 2, 4, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02544. -/
noncomputable def v02544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 31 ⟨5, 220, 2, 4, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02545. -/
noncomputable def v02545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 32 ⟨5, 220, 2, 4, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02546. -/
noncomputable def v02546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 33 ⟨5, 220, 2, 4, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02547. -/
noncomputable def v02547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 34 ⟨5, 220, 2, 4, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02548. -/
noncomputable def v02548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 35 ⟨5, 220, 2, 4, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02549. -/
noncomputable def v02549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 36 ⟨5, 220, 2, 4, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02550. -/
noncomputable def v02550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 37 ⟨5, 220, 2, 4, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02551. -/
noncomputable def v02551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys220
    EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid 38 ⟨5, 220, 2, 4, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02552. -/
noncomputable def v02552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 0 ⟨5, 221, 0, 0, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02553. -/
noncomputable def v02553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 1 ⟨5, 221, 0, 0, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02554. -/
noncomputable def v02554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 2 ⟨5, 221, 0, 0, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02555. -/
noncomputable def v02555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 3 ⟨5, 221, 0, 0, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02556. -/
noncomputable def v02556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 4 ⟨5, 221, 0, 0, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02557. -/
noncomputable def v02557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 5 ⟨5, 221, 0, 0, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02558. -/
noncomputable def v02558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 6 ⟨5, 221, 0, 0, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02559. -/
noncomputable def v02559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 7 ⟨5, 221, 0, 0, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02560. -/
noncomputable def v02560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 8 ⟨5, 221, 0, 0, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02561. -/
noncomputable def v02561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 9 ⟨5, 221, 0, 0, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02562. -/
noncomputable def v02562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 10 ⟨5, 221, 0, 0, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02563. -/
noncomputable def v02563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 11 ⟨5, 221, 0, 0, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02564. -/
noncomputable def v02564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 12 ⟨5, 221, 0, 0, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02565. -/
noncomputable def v02565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 13 ⟨5, 221, 0, 2, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02566. -/
noncomputable def v02566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 14 ⟨5, 221, 0, 2, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02567. -/
noncomputable def v02567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 15 ⟨5, 221, 0, 2, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02568. -/
noncomputable def v02568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 16 ⟨5, 221, 0, 2, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02569. -/
noncomputable def v02569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 17 ⟨5, 221, 0, 2, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02570. -/
noncomputable def v02570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 18 ⟨5, 221, 0, 2, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02571. -/
noncomputable def v02571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 19 ⟨5, 221, 0, 2, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02572. -/
noncomputable def v02572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 20 ⟨5, 221, 0, 2, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02573. -/
noncomputable def v02573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 21 ⟨5, 221, 0, 2, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02574. -/
noncomputable def v02574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 22 ⟨5, 221, 0, 2, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02575. -/
noncomputable def v02575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 23 ⟨5, 221, 0, 2, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02576. -/
noncomputable def v02576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 24 ⟨5, 221, 0, 2, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02577. -/
noncomputable def v02577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 25 ⟨5, 221, 0, 2, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02578. -/
noncomputable def v02578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 26 ⟨5, 221, 0, 2, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02579. -/
noncomputable def v02579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 27 ⟨5, 221, 0, 2, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02580. -/
noncomputable def v02580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 28 ⟨5, 221, 0, 2, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02581. -/
noncomputable def v02581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 29 ⟨5, 221, 0, 2, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02582. -/
noncomputable def v02582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 30 ⟨5, 221, 0, 2, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02583. -/
noncomputable def v02583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 31 ⟨5, 221, 0, 2, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02584. -/
noncomputable def v02584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 32 ⟨5, 221, 0, 2, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02585. -/
noncomputable def v02585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 33 ⟨5, 221, 0, 2, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02586. -/
noncomputable def v02586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 34 ⟨5, 221, 0, 3, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02587. -/
noncomputable def v02587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 35 ⟨5, 221, 0, 3, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02588. -/
noncomputable def v02588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 36 ⟨5, 221, 0, 3, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02589. -/
noncomputable def v02589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 37 ⟨5, 221, 0, 3, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02590. -/
noncomputable def v02590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 38 ⟨5, 221, 0, 3, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02591. -/
noncomputable def v02591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 39 ⟨5, 221, 0, 3, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02592. -/
noncomputable def v02592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 40 ⟨5, 221, 0, 3, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02593. -/
noncomputable def v02593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 41 ⟨5, 221, 0, 3, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02594. -/
noncomputable def v02594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 42 ⟨5, 221, 0, 3, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02595. -/
noncomputable def v02595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 43 ⟨5, 221, 0, 3, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02596. -/
noncomputable def v02596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 44 ⟨5, 221, 0, 3, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02597. -/
noncomputable def v02597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 45 ⟨5, 221, 0, 3, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02598. -/
noncomputable def v02598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 46 ⟨5, 221, 0, 3, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02599. -/
noncomputable def v02599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 47 ⟨5, 221, 0, 3, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02600. -/
noncomputable def v02600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 48 ⟨5, 221, 0, 3, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02601. -/
noncomputable def v02601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 49 ⟨5, 221, 0, 3, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02602. -/
noncomputable def v02602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 50 ⟨5, 221, 0, 3, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02603. -/
noncomputable def v02603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 51 ⟨5, 221, 0, 3, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02604. -/
noncomputable def v02604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 52 ⟨5, 221, 0, 3, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02605. -/
noncomputable def v02605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 53 ⟨5, 221, 0, 3, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02606. -/
noncomputable def v02606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 54 ⟨5, 221, 0, 3, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02607. -/
noncomputable def v02607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 55 ⟨5, 221, 0, 7, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02608. -/
noncomputable def v02608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 56 ⟨5, 221, 0, 7, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02609. -/
noncomputable def v02609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 57 ⟨5, 221, 0, 7, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02610. -/
noncomputable def v02610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 58 ⟨5, 221, 0, 7, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02611. -/
noncomputable def v02611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 59 ⟨5, 221, 0, 7, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02612. -/
noncomputable def v02612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 60 ⟨5, 221, 0, 7, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02613. -/
noncomputable def v02613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 61 ⟨5, 221, 0, 7, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02614. -/
noncomputable def v02614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 62 ⟨5, 221, 0, 7, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02615. -/
noncomputable def v02615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 63 ⟨5, 221, 0, 7, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02616. -/
noncomputable def v02616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 64 ⟨5, 221, 0, 7, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02617. -/
noncomputable def v02617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 65 ⟨5, 221, 0, 7, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02618. -/
noncomputable def v02618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 66 ⟨5, 221, 0, 7, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02619. -/
noncomputable def v02619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 67 ⟨5, 221, 0, 7, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02620. -/
noncomputable def v02620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 68 ⟨5, 221, 2, 2, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02621. -/
noncomputable def v02621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 69 ⟨5, 221, 2, 2, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02622. -/
noncomputable def v02622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 70 ⟨5, 221, 2, 2, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02623. -/
noncomputable def v02623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 71 ⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02624. -/
noncomputable def v02624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 72 ⟨5, 221, 2, 2, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02625. -/
noncomputable def v02625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 73 ⟨5, 221, 2, 2, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02626. -/
noncomputable def v02626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 74 ⟨5, 221, 2, 2, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02627. -/
noncomputable def v02627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 75 ⟨5, 221, 2, 2, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02628. -/
noncomputable def v02628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 76 ⟨5, 221, 2, 2, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02629. -/
noncomputable def v02629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 77 ⟨5, 221, 2, 2, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02630. -/
noncomputable def v02630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 78 ⟨5, 221, 2, 2, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02631. -/
noncomputable def v02631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 79 ⟨5, 221, 2, 2, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02632. -/
noncomputable def v02632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 80 ⟨5, 221, 2, 2, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02633. -/
noncomputable def v02633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 81 ⟨5, 221, 2, 2, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02634. -/
noncomputable def v02634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 82 ⟨5, 221, 2, 2, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02635. -/
noncomputable def v02635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 83 ⟨5, 221, 2, 2, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02636. -/
noncomputable def v02636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 84 ⟨5, 221, 2, 2, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02637. -/
noncomputable def v02637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 85 ⟨5, 221, 2, 2, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02638. -/
noncomputable def v02638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 86 ⟨5, 221, 2, 2, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02639. -/
noncomputable def v02639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 87 ⟨5, 221, 2, 2, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02640. -/
noncomputable def v02640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 88 ⟨5, 221, 2, 2, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02641. -/
noncomputable def v02641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 89 ⟨5, 221, 2, 3, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02642. -/
noncomputable def v02642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 90 ⟨5, 221, 2, 3, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02643. -/
noncomputable def v02643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 91 ⟨5, 221, 2, 3, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02644. -/
noncomputable def v02644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 92 ⟨5, 221, 2, 3, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02645. -/
noncomputable def v02645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 93 ⟨5, 221, 2, 3, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02646. -/
noncomputable def v02646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 94 ⟨5, 221, 2, 3, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02647. -/
noncomputable def v02647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 95 ⟨5, 221, 2, 3, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02648. -/
noncomputable def v02648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 96 ⟨5, 221, 2, 3, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02649. -/
noncomputable def v02649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 97 ⟨5, 221, 2, 3, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02650. -/
noncomputable def v02650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 98 ⟨5, 221, 2, 3, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02651. -/
noncomputable def v02651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 99 ⟨5, 221, 2, 3, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02652. -/
noncomputable def v02652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 100 ⟨5, 221, 2, 3, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02653. -/
noncomputable def v02653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 101 ⟨5, 221, 2, 3, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02654. -/
noncomputable def v02654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 102 ⟨5, 221, 2, 3, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02655. -/
noncomputable def v02655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 103 ⟨5, 221, 2, 3, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02656. -/
noncomputable def v02656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 104 ⟨5, 221, 2, 3, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02657. -/
noncomputable def v02657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 105 ⟨5, 221, 2, 3, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02658. -/
noncomputable def v02658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 106 ⟨5, 221, 2, 3, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02659. -/
noncomputable def v02659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 107 ⟨5, 221, 2, 3, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02660. -/
noncomputable def v02660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 108 ⟨5, 221, 2, 3, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02661. -/
noncomputable def v02661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 109 ⟨5, 221, 2, 3, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02662. -/
noncomputable def v02662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 110 ⟨5, 221, 2, 4, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02663. -/
noncomputable def v02663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 111 ⟨5, 221, 2, 4, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02664. -/
noncomputable def v02664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 112 ⟨5, 221, 2, 4, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02665. -/
noncomputable def v02665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 113 ⟨5, 221, 2, 4, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02666. -/
noncomputable def v02666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 114 ⟨5, 221, 2, 4, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02667. -/
noncomputable def v02667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 115 ⟨5, 221, 2, 4, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02668. -/
noncomputable def v02668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 116 ⟨5, 221, 2, 4, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02669. -/
noncomputable def v02669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 117 ⟨5, 221, 2, 4, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02670. -/
noncomputable def v02670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 118 ⟨5, 221, 2, 4, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02671. -/
noncomputable def v02671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 119 ⟨5, 221, 2, 4, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02672. -/
noncomputable def v02672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 120 ⟨5, 221, 2, 4, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02673. -/
noncomputable def v02673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 121 ⟨5, 221, 2, 4, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02674. -/
noncomputable def v02674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 122 ⟨5, 221, 2, 4, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02675. -/
noncomputable def v02675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 123 ⟨5, 221, 2, 6, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02676. -/
noncomputable def v02676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 124 ⟨5, 221, 2, 6, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02677. -/
noncomputable def v02677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 125 ⟨5, 221, 2, 6, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02678. -/
noncomputable def v02678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 126 ⟨5, 221, 2, 6, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02679. -/
noncomputable def v02679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 127 ⟨5, 221, 2, 6, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02680. -/
noncomputable def v02680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 128 ⟨5, 221, 2, 6, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02681. -/
noncomputable def v02681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 129 ⟨5, 221, 2, 6, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02682. -/
noncomputable def v02682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 130 ⟨5, 221, 2, 6, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02683. -/
noncomputable def v02683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 131 ⟨5, 221, 2, 6, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02684. -/
noncomputable def v02684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 132 ⟨5, 221, 2, 6, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02685. -/
noncomputable def v02685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 133 ⟨5, 221, 2, 6, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02686. -/
noncomputable def v02686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 134 ⟨5, 221, 2, 6, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02687. -/
noncomputable def v02687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 135 ⟨5, 221, 2, 6, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02688. -/
noncomputable def v02688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 136 ⟨5, 221, 2, 6, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02689. -/
noncomputable def v02689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 137 ⟨5, 221, 2, 6, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02690. -/
noncomputable def v02690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 138 ⟨5, 221, 2, 6, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02691. -/
noncomputable def v02691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 139 ⟨5, 221, 2, 6, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02692. -/
noncomputable def v02692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 140 ⟨5, 221, 2, 6, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02693. -/
noncomputable def v02693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 141 ⟨5, 221, 2, 6, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02694. -/
noncomputable def v02694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 142 ⟨5, 221, 2, 6, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02695. -/
noncomputable def v02695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 143 ⟨5, 221, 2, 6, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02696. -/
noncomputable def v02696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 144 ⟨5, 221, 2, 7, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02697. -/
noncomputable def v02697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 145 ⟨5, 221, 2, 7, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02698. -/
noncomputable def v02698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 146 ⟨5, 221, 2, 7, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02699. -/
noncomputable def v02699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 147 ⟨5, 221, 2, 7, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02700. -/
noncomputable def v02700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 148 ⟨5, 221, 2, 7, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02701. -/
noncomputable def v02701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 149 ⟨5, 221, 2, 7, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02702. -/
noncomputable def v02702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 150 ⟨5, 221, 2, 7, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02703. -/
noncomputable def v02703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 151 ⟨5, 221, 2, 7, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02704. -/
noncomputable def v02704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 152 ⟨5, 221, 2, 7, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02705. -/
noncomputable def v02705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 153 ⟨5, 221, 2, 7, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02706. -/
noncomputable def v02706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 154 ⟨5, 221, 2, 7, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02707. -/
noncomputable def v02707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 155 ⟨5, 221, 2, 7, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02708. -/
noncomputable def v02708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 156 ⟨5, 221, 2, 7, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02709. -/
noncomputable def v02709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 157 ⟨5, 221, 2, 7, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02710. -/
noncomputable def v02710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 158 ⟨5, 221, 2, 7, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02711. -/
noncomputable def v02711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 159 ⟨5, 221, 2, 7, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02712. -/
noncomputable def v02712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 160 ⟨5, 221, 2, 7, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02713. -/
noncomputable def v02713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 161 ⟨5, 221, 2, 7, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02714. -/
noncomputable def v02714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 162 ⟨5, 221, 2, 7, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02715. -/
noncomputable def v02715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 163 ⟨5, 221, 2, 7, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02716. -/
noncomputable def v02716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 164 ⟨5, 221, 2, 7, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02717. -/
noncomputable def v02717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 165 ⟨5, 221, 3, 3, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02718. -/
noncomputable def v02718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 166 ⟨5, 221, 3, 3, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02719. -/
noncomputable def v02719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 167 ⟨5, 221, 3, 3, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02720. -/
noncomputable def v02720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 168 ⟨5, 221, 3, 3, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02721. -/
noncomputable def v02721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 169 ⟨5, 221, 3, 3, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02722. -/
noncomputable def v02722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 170 ⟨5, 221, 3, 3, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02723. -/
noncomputable def v02723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 171 ⟨5, 221, 3, 3, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02724. -/
noncomputable def v02724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 172 ⟨5, 221, 3, 3, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02725. -/
noncomputable def v02725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 173 ⟨5, 221, 3, 3, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02726. -/
noncomputable def v02726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 174 ⟨5, 221, 3, 3, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02727. -/
noncomputable def v02727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 175 ⟨5, 221, 3, 3, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02728. -/
noncomputable def v02728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 176 ⟨5, 221, 3, 3, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02729. -/
noncomputable def v02729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 177 ⟨5, 221, 3, 3, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02730. -/
noncomputable def v02730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 178 ⟨5, 221, 3, 3, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02731. -/
noncomputable def v02731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 179 ⟨5, 221, 3, 3, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02732. -/
noncomputable def v02732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 180 ⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02733. -/
noncomputable def v02733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 181 ⟨5, 221, 3, 3, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02734. -/
noncomputable def v02734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 182 ⟨5, 221, 3, 3, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02735. -/
noncomputable def v02735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 183 ⟨5, 221, 3, 3, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02736. -/
noncomputable def v02736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 184 ⟨5, 221, 3, 3, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02737. -/
noncomputable def v02737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 185 ⟨5, 221, 3, 3, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02738. -/
noncomputable def v02738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 186 ⟨5, 221, 3, 6, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02739. -/
noncomputable def v02739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 187 ⟨5, 221, 3, 6, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02740. -/
noncomputable def v02740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 188 ⟨5, 221, 3, 6, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02741. -/
noncomputable def v02741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 189 ⟨5, 221, 3, 6, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02742. -/
noncomputable def v02742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 190 ⟨5, 221, 3, 6, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02743. -/
noncomputable def v02743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 191 ⟨5, 221, 3, 6, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02744. -/
noncomputable def v02744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 192 ⟨5, 221, 3, 6, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02745. -/
noncomputable def v02745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 193 ⟨5, 221, 3, 6, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02746. -/
noncomputable def v02746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 194 ⟨5, 221, 3, 6, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02747. -/
noncomputable def v02747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 195 ⟨5, 221, 3, 6, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02748. -/
noncomputable def v02748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 196 ⟨5, 221, 3, 6, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02749. -/
noncomputable def v02749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 197 ⟨5, 221, 3, 6, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02750. -/
noncomputable def v02750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 198 ⟨5, 221, 3, 6, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02751. -/
noncomputable def v02751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 199 ⟨5, 221, 3, 7, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02752. -/
noncomputable def v02752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 200 ⟨5, 221, 3, 7, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02753. -/
noncomputable def v02753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 201 ⟨5, 221, 3, 7, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02754. -/
noncomputable def v02754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 202 ⟨5, 221, 3, 7, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02755. -/
noncomputable def v02755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 203 ⟨5, 221, 3, 7, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02756. -/
noncomputable def v02756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 204 ⟨5, 221, 3, 7, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02757. -/
noncomputable def v02757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 205 ⟨5, 221, 3, 7, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02758. -/
noncomputable def v02758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 206 ⟨5, 221, 3, 7, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02759. -/
noncomputable def v02759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 207 ⟨5, 221, 3, 7, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02760. -/
noncomputable def v02760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 208 ⟨5, 221, 3, 7, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02761. -/
noncomputable def v02761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 209 ⟨5, 221, 3, 7, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02762. -/
noncomputable def v02762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 210 ⟨5, 221, 3, 7, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02763. -/
noncomputable def v02763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 211 ⟨5, 221, 3, 7, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02764. -/
noncomputable def v02764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 212 ⟨5, 221, 3, 7, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02765. -/
noncomputable def v02765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 213 ⟨5, 221, 3, 7, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02766. -/
noncomputable def v02766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 214 ⟨5, 221, 3, 7, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02767. -/
noncomputable def v02767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 215 ⟨5, 221, 3, 7, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02768. -/
noncomputable def v02768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 216 ⟨5, 221, 3, 7, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02769. -/
noncomputable def v02769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 217 ⟨5, 221, 3, 7, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02770. -/
noncomputable def v02770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 218 ⟨5, 221, 3, 7, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02771. -/
noncomputable def v02771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 219 ⟨5, 221, 3, 7, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02772. -/
noncomputable def v02772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 220 ⟨5, 221, 7, 7, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02773. -/
noncomputable def v02773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 221 ⟨5, 221, 7, 7, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02774. -/
noncomputable def v02774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 222 ⟨5, 221, 7, 7, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02775. -/
noncomputable def v02775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 223 ⟨5, 221, 7, 7, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02776. -/
noncomputable def v02776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 224 ⟨5, 221, 7, 7, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02777. -/
noncomputable def v02777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 225 ⟨5, 221, 7, 7, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02778. -/
noncomputable def v02778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 226 ⟨5, 221, 7, 7, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02779. -/
noncomputable def v02779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 227 ⟨5, 221, 7, 7, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02780. -/
noncomputable def v02780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 228 ⟨5, 221, 7, 7, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02781. -/
noncomputable def v02781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 229 ⟨5, 221, 7, 7, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02782. -/
noncomputable def v02782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 230 ⟨5, 221, 7, 7, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02783. -/
noncomputable def v02783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 231 ⟨5, 221, 7, 7, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02784. -/
noncomputable def v02784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys221
    EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid 232 ⟨5, 221, 7, 7, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02785. -/
noncomputable def v02785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 0 ⟨5, 223, 0, 0, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02786. -/
noncomputable def v02786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 1 ⟨5, 223, 0, 0, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02787. -/
noncomputable def v02787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 2 ⟨5, 223, 0, 0, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02788. -/
noncomputable def v02788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 3 ⟨5, 223, 0, 0, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02789. -/
noncomputable def v02789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 4 ⟨5, 223, 0, 0, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02790. -/
noncomputable def v02790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 5 ⟨5, 223, 0, 0, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02791. -/
noncomputable def v02791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 6 ⟨5, 223, 0, 0, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02792. -/
noncomputable def v02792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 7 ⟨5, 223, 0, 0, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02793. -/
noncomputable def v02793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 8 ⟨5, 223, 0, 0, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02794. -/
noncomputable def v02794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 9 ⟨5, 223, 0, 0, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02795. -/
noncomputable def v02795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 10 ⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02796. -/
noncomputable def v02796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 11 ⟨5, 223, 0, 0, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02797. -/
noncomputable def v02797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 12 ⟨5, 223, 0, 0, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02798. -/
noncomputable def v02798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 13 ⟨5, 223, 0, 0, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02799. -/
noncomputable def v02799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 14 ⟨5, 223, 0, 0, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02800. -/
noncomputable def v02800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 15 ⟨5, 223, 0, 0, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02801. -/
noncomputable def v02801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 16 ⟨5, 223, 0, 0, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02802. -/
noncomputable def v02802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 17 ⟨5, 223, 0, 0, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02803. -/
noncomputable def v02803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 18 ⟨5, 223, 0, 0, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02804. -/
noncomputable def v02804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 19 ⟨5, 223, 0, 0, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02805. -/
noncomputable def v02805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 20 ⟨5, 223, 0, 0, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02806. -/
noncomputable def v02806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 21 ⟨5, 223, 0, 1, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02807. -/
noncomputable def v02807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 22 ⟨5, 223, 0, 1, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02808. -/
noncomputable def v02808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 23 ⟨5, 223, 0, 1, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02809. -/
noncomputable def v02809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 24 ⟨5, 223, 0, 1, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02810. -/
noncomputable def v02810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 25 ⟨5, 223, 0, 1, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02811. -/
noncomputable def v02811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 26 ⟨5, 223, 0, 1, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02812. -/
noncomputable def v02812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 27 ⟨5, 223, 0, 1, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02813. -/
noncomputable def v02813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 28 ⟨5, 223, 0, 1, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02814. -/
noncomputable def v02814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 29 ⟨5, 223, 0, 1, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02815. -/
noncomputable def v02815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 30 ⟨5, 223, 0, 1, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02816. -/
noncomputable def v02816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 31 ⟨5, 223, 0, 1, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02817. -/
noncomputable def v02817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 32 ⟨5, 223, 0, 1, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02818. -/
noncomputable def v02818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 33 ⟨5, 223, 0, 1, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02819. -/
noncomputable def v02819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 34 ⟨5, 223, 0, 2, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02820. -/
noncomputable def v02820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 35 ⟨5, 223, 0, 2, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02821. -/
noncomputable def v02821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 36 ⟨5, 223, 0, 2, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02822. -/
noncomputable def v02822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 37 ⟨5, 223, 0, 2, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02823. -/
noncomputable def v02823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 38 ⟨5, 223, 0, 2, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02824. -/
noncomputable def v02824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 39 ⟨5, 223, 0, 2, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02825. -/
noncomputable def v02825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 40 ⟨5, 223, 0, 2, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02826. -/
noncomputable def v02826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 41 ⟨5, 223, 0, 2, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02827. -/
noncomputable def v02827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 42 ⟨5, 223, 0, 2, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02828. -/
noncomputable def v02828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 43 ⟨5, 223, 0, 2, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02829. -/
noncomputable def v02829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 44 ⟨5, 223, 0, 2, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02830. -/
noncomputable def v02830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 45 ⟨5, 223, 0, 2, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02831. -/
noncomputable def v02831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 46 ⟨5, 223, 0, 2, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02832. -/
noncomputable def v02832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 47 ⟨5, 223, 0, 2, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02833. -/
noncomputable def v02833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 48 ⟨5, 223, 0, 2, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02834. -/
noncomputable def v02834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 49 ⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02835. -/
noncomputable def v02835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 50 ⟨5, 223, 0, 2, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02836. -/
noncomputable def v02836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 51 ⟨5, 223, 0, 2, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02837. -/
noncomputable def v02837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 52 ⟨5, 223, 0, 2, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02838. -/
noncomputable def v02838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 53 ⟨5, 223, 0, 2, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02839. -/
noncomputable def v02839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 54 ⟨5, 223, 0, 2, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02840. -/
noncomputable def v02840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 55 ⟨5, 223, 0, 3, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02841. -/
noncomputable def v02841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 56 ⟨5, 223, 0, 3, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02842. -/
noncomputable def v02842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 57 ⟨5, 223, 0, 3, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02843. -/
noncomputable def v02843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 58 ⟨5, 223, 0, 3, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02844. -/
noncomputable def v02844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 59 ⟨5, 223, 0, 3, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02845. -/
noncomputable def v02845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 60 ⟨5, 223, 0, 3, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02846. -/
noncomputable def v02846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 61 ⟨5, 223, 0, 3, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02847. -/
noncomputable def v02847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 62 ⟨5, 223, 0, 3, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02848. -/
noncomputable def v02848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 63 ⟨5, 223, 0, 3, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02849. -/
noncomputable def v02849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 64 ⟨5, 223, 0, 3, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02850. -/
noncomputable def v02850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 65 ⟨5, 223, 0, 3, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02851. -/
noncomputable def v02851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 66 ⟨5, 223, 0, 3, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02852. -/
noncomputable def v02852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 67 ⟨5, 223, 0, 3, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02853. -/
noncomputable def v02853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 68 ⟨5, 223, 0, 3, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02854. -/
noncomputable def v02854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 69 ⟨5, 223, 0, 3, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02855. -/
noncomputable def v02855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 70 ⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02856. -/
noncomputable def v02856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 71 ⟨5, 223, 0, 3, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02857. -/
noncomputable def v02857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 72 ⟨5, 223, 0, 3, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02858. -/
noncomputable def v02858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 73 ⟨5, 223, 0, 3, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02859. -/
noncomputable def v02859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 74 ⟨5, 223, 0, 3, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02860. -/
noncomputable def v02860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 75 ⟨5, 223, 0, 3, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02861. -/
noncomputable def v02861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 76 ⟨5, 223, 0, 4, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02862. -/
noncomputable def v02862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 77 ⟨5, 223, 0, 4, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02863. -/
noncomputable def v02863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 78 ⟨5, 223, 0, 4, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02864. -/
noncomputable def v02864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 79 ⟨5, 223, 0, 4, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02865. -/
noncomputable def v02865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 80 ⟨5, 223, 0, 4, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02866. -/
noncomputable def v02866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 81 ⟨5, 223, 0, 4, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02867. -/
noncomputable def v02867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 82 ⟨5, 223, 0, 4, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02868. -/
noncomputable def v02868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 83 ⟨5, 223, 0, 4, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02869. -/
noncomputable def v02869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 84 ⟨5, 223, 0, 4, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02870. -/
noncomputable def v02870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 85 ⟨5, 223, 0, 4, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02871. -/
noncomputable def v02871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 86 ⟨5, 223, 0, 4, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02872. -/
noncomputable def v02872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 87 ⟨5, 223, 0, 4, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02873. -/
noncomputable def v02873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 88 ⟨5, 223, 0, 4, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02874. -/
noncomputable def v02874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 89 ⟨5, 223, 0, 4, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02875. -/
noncomputable def v02875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 90 ⟨5, 223, 0, 4, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02876. -/
noncomputable def v02876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 91 ⟨5, 223, 0, 4, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02877. -/
noncomputable def v02877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 92 ⟨5, 223, 0, 4, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02878. -/
noncomputable def v02878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 93 ⟨5, 223, 0, 4, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02879. -/
noncomputable def v02879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 94 ⟨5, 223, 0, 4, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02880. -/
noncomputable def v02880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 95 ⟨5, 223, 0, 4, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02881. -/
noncomputable def v02881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 96 ⟨5, 223, 0, 4, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02882. -/
noncomputable def v02882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 97 ⟨5, 223, 0, 6, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02883. -/
noncomputable def v02883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 98 ⟨5, 223, 0, 6, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02884. -/
noncomputable def v02884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 99 ⟨5, 223, 0, 6, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02885. -/
noncomputable def v02885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 100 ⟨5, 223, 0, 6, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02886. -/
noncomputable def v02886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 101 ⟨5, 223, 0, 6, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02887. -/
noncomputable def v02887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 102 ⟨5, 223, 0, 6, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02888. -/
noncomputable def v02888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 103 ⟨5, 223, 0, 6, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02889. -/
noncomputable def v02889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 104 ⟨5, 223, 0, 6, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02890. -/
noncomputable def v02890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 105 ⟨5, 223, 0, 6, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02891. -/
noncomputable def v02891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 106 ⟨5, 223, 0, 6, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02892. -/
noncomputable def v02892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 107 ⟨5, 223, 0, 6, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02893. -/
noncomputable def v02893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 108 ⟨5, 223, 0, 6, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02894. -/
noncomputable def v02894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 109 ⟨5, 223, 0, 6, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02895. -/
noncomputable def v02895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 110 ⟨5, 223, 0, 6, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02896. -/
noncomputable def v02896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 111 ⟨5, 223, 0, 6, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02897. -/
noncomputable def v02897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 112 ⟨5, 223, 0, 6, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02898. -/
noncomputable def v02898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 113 ⟨5, 223, 0, 6, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02899. -/
noncomputable def v02899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 114 ⟨5, 223, 0, 6, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02900. -/
noncomputable def v02900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 115 ⟨5, 223, 0, 6, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02901. -/
noncomputable def v02901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 116 ⟨5, 223, 0, 6, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02902. -/
noncomputable def v02902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 117 ⟨5, 223, 0, 6, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02903. -/
noncomputable def v02903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 118 ⟨5, 223, 0, 7, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02904. -/
noncomputable def v02904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 119 ⟨5, 223, 0, 7, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02905. -/
noncomputable def v02905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 120 ⟨5, 223, 0, 7, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02906. -/
noncomputable def v02906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 121 ⟨5, 223, 0, 7, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02907. -/
noncomputable def v02907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 122 ⟨5, 223, 0, 7, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02908. -/
noncomputable def v02908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 123 ⟨5, 223, 0, 7, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02909. -/
noncomputable def v02909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 124 ⟨5, 223, 0, 7, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02910. -/
noncomputable def v02910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 125 ⟨5, 223, 0, 7, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02911. -/
noncomputable def v02911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 126 ⟨5, 223, 0, 7, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02912. -/
noncomputable def v02912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 127 ⟨5, 223, 0, 7, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02913. -/
noncomputable def v02913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 128 ⟨5, 223, 0, 7, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02914. -/
noncomputable def v02914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 129 ⟨5, 223, 0, 7, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02915. -/
noncomputable def v02915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 130 ⟨5, 223, 0, 7, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02916. -/
noncomputable def v02916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 131 ⟨5, 223, 0, 7, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02917. -/
noncomputable def v02917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 132 ⟨5, 223, 0, 7, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02918. -/
noncomputable def v02918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 133 ⟨5, 223, 0, 7, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02919. -/
noncomputable def v02919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 134 ⟨5, 223, 0, 7, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02920. -/
noncomputable def v02920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 135 ⟨5, 223, 0, 7, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02921. -/
noncomputable def v02921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 136 ⟨5, 223, 0, 7, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02922. -/
noncomputable def v02922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 137 ⟨5, 223, 0, 7, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02923. -/
noncomputable def v02923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 138 ⟨5, 223, 0, 7, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02924. -/
noncomputable def v02924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 139 ⟨5, 223, 2, 2, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02925. -/
noncomputable def v02925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 140 ⟨5, 223, 2, 2, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02926. -/
noncomputable def v02926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 141 ⟨5, 223, 2, 2, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02927. -/
noncomputable def v02927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 142 ⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02928. -/
noncomputable def v02928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 143 ⟨5, 223, 2, 2, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02929. -/
noncomputable def v02929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 144 ⟨5, 223, 2, 2, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02930. -/
noncomputable def v02930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 145 ⟨5, 223, 2, 2, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02931. -/
noncomputable def v02931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 146 ⟨5, 223, 2, 2, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02932. -/
noncomputable def v02932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 147 ⟨5, 223, 2, 2, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02933. -/
noncomputable def v02933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 148 ⟨5, 223, 2, 2, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02934. -/
noncomputable def v02934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 149 ⟨5, 223, 2, 2, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02935. -/
noncomputable def v02935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 150 ⟨5, 223, 2, 2, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02936. -/
noncomputable def v02936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 151 ⟨5, 223, 2, 2, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02937. -/
noncomputable def v02937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 152 ⟨5, 223, 2, 2, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02938. -/
noncomputable def v02938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 153 ⟨5, 223, 2, 2, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02939. -/
noncomputable def v02939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 154 ⟨5, 223, 2, 2, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02940. -/
noncomputable def v02940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 155 ⟨5, 223, 2, 2, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02941. -/
noncomputable def v02941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 156 ⟨5, 223, 2, 2, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02942. -/
noncomputable def v02942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 157 ⟨5, 223, 2, 2, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02943. -/
noncomputable def v02943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 158 ⟨5, 223, 2, 2, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02944. -/
noncomputable def v02944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 159 ⟨5, 223, 2, 2, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02945. -/
noncomputable def v02945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 160 ⟨5, 223, 2, 3, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02946. -/
noncomputable def v02946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 161 ⟨5, 223, 2, 3, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02947. -/
noncomputable def v02947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 162 ⟨5, 223, 2, 3, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02948. -/
noncomputable def v02948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 163 ⟨5, 223, 2, 3, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02949. -/
noncomputable def v02949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 164 ⟨5, 223, 2, 3, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02950. -/
noncomputable def v02950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 165 ⟨5, 223, 2, 3, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02951. -/
noncomputable def v02951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 166 ⟨5, 223, 2, 3, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02952. -/
noncomputable def v02952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 167 ⟨5, 223, 2, 3, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02953. -/
noncomputable def v02953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 168 ⟨5, 223, 2, 3, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02954. -/
noncomputable def v02954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 169 ⟨5, 223, 2, 3, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02955. -/
noncomputable def v02955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 170 ⟨5, 223, 2, 3, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02956. -/
noncomputable def v02956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 171 ⟨5, 223, 2, 3, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02957. -/
noncomputable def v02957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 172 ⟨5, 223, 2, 3, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02958. -/
noncomputable def v02958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 173 ⟨5, 223, 2, 4, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02959. -/
noncomputable def v02959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 174 ⟨5, 223, 2, 4, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02960. -/
noncomputable def v02960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 175 ⟨5, 223, 2, 4, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02961. -/
noncomputable def v02961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 176 ⟨5, 223, 2, 4, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02962. -/
noncomputable def v02962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 177 ⟨5, 223, 2, 4, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02963. -/
noncomputable def v02963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 178 ⟨5, 223, 2, 4, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02964. -/
noncomputable def v02964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 179 ⟨5, 223, 2, 4, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02965. -/
noncomputable def v02965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 180 ⟨5, 223, 2, 4, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02966. -/
noncomputable def v02966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 181 ⟨5, 223, 2, 4, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02967. -/
noncomputable def v02967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 182 ⟨5, 223, 2, 4, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02968. -/
noncomputable def v02968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 183 ⟨5, 223, 2, 4, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02969. -/
noncomputable def v02969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 184 ⟨5, 223, 2, 4, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02970. -/
noncomputable def v02970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 185 ⟨5, 223, 2, 4, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02971. -/
noncomputable def v02971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 186 ⟨5, 223, 2, 4, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02972. -/
noncomputable def v02972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 187 ⟨5, 223, 2, 4, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02973. -/
noncomputable def v02973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 188 ⟨5, 223, 2, 4, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02974. -/
noncomputable def v02974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 189 ⟨5, 223, 2, 4, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02975. -/
noncomputable def v02975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 190 ⟨5, 223, 2, 4, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02976. -/
noncomputable def v02976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 191 ⟨5, 223, 2, 4, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02977. -/
noncomputable def v02977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 192 ⟨5, 223, 2, 4, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02978. -/
noncomputable def v02978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 193 ⟨5, 223, 2, 4, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02979. -/
noncomputable def v02979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 194 ⟨5, 223, 2, 6, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02980. -/
noncomputable def v02980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 195 ⟨5, 223, 2, 6, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02981. -/
noncomputable def v02981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 196 ⟨5, 223, 2, 6, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02982. -/
noncomputable def v02982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 197 ⟨5, 223, 2, 6, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02983. -/
noncomputable def v02983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 198 ⟨5, 223, 2, 6, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02984. -/
noncomputable def v02984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 199 ⟨5, 223, 2, 6, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02985. -/
noncomputable def v02985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 200 ⟨5, 223, 2, 6, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02986. -/
noncomputable def v02986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 201 ⟨5, 223, 2, 6, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02987. -/
noncomputable def v02987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 202 ⟨5, 223, 2, 6, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02988. -/
noncomputable def v02988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 203 ⟨5, 223, 2, 6, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02989. -/
noncomputable def v02989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 204 ⟨5, 223, 2, 6, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02990. -/
noncomputable def v02990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 205 ⟨5, 223, 2, 6, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02991. -/
noncomputable def v02991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 206 ⟨5, 223, 2, 6, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02992. -/
noncomputable def v02992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 207 ⟨5, 223, 2, 6, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02993. -/
noncomputable def v02993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 208 ⟨5, 223, 2, 6, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02994. -/
noncomputable def v02994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 209 ⟨5, 223, 2, 6, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02995. -/
noncomputable def v02995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 210 ⟨5, 223, 2, 6, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02996. -/
noncomputable def v02996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 211 ⟨5, 223, 2, 6, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02997. -/
noncomputable def v02997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 212 ⟨5, 223, 2, 6, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02998. -/
noncomputable def v02998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 213 ⟨5, 223, 2, 6, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 02999. -/
noncomputable def v02999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 214 ⟨5, 223, 2, 6, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03000. -/
noncomputable def v03000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 215 ⟨5, 223, 2, 7, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03001. -/
noncomputable def v03001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 216 ⟨5, 223, 2, 7, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03002. -/
noncomputable def v03002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 217 ⟨5, 223, 2, 7, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03003. -/
noncomputable def v03003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 218 ⟨5, 223, 2, 7, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03004. -/
noncomputable def v03004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 219 ⟨5, 223, 2, 7, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03005. -/
noncomputable def v03005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 220 ⟨5, 223, 2, 7, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03006. -/
noncomputable def v03006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 221 ⟨5, 223, 2, 7, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03007. -/
noncomputable def v03007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 222 ⟨5, 223, 2, 7, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03008. -/
noncomputable def v03008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 223 ⟨5, 223, 2, 7, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03009. -/
noncomputable def v03009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 224 ⟨5, 223, 2, 7, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03010. -/
noncomputable def v03010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 225 ⟨5, 223, 2, 7, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03011. -/
noncomputable def v03011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 226 ⟨5, 223, 2, 7, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03012. -/
noncomputable def v03012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 227 ⟨5, 223, 2, 7, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03013. -/
noncomputable def v03013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 228 ⟨5, 223, 2, 7, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03014. -/
noncomputable def v03014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 229 ⟨5, 223, 2, 7, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03015. -/
noncomputable def v03015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 230 ⟨5, 223, 2, 7, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03016. -/
noncomputable def v03016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 231 ⟨5, 223, 2, 7, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03017. -/
noncomputable def v03017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 232 ⟨5, 223, 2, 7, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03018. -/
noncomputable def v03018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 233 ⟨5, 223, 2, 7, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03019. -/
noncomputable def v03019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 234 ⟨5, 223, 2, 7, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03020. -/
noncomputable def v03020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 235 ⟨5, 223, 2, 7, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03021. -/
noncomputable def v03021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 236 ⟨5, 223, 4, 4, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03022. -/
noncomputable def v03022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 237 ⟨5, 223, 4, 4, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03023. -/
noncomputable def v03023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 238 ⟨5, 223, 4, 4, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03024. -/
noncomputable def v03024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 239 ⟨5, 223, 4, 4, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03025. -/
noncomputable def v03025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 240 ⟨5, 223, 4, 4, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03026. -/
noncomputable def v03026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 241 ⟨5, 223, 4, 4, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03027. -/
noncomputable def v03027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 242 ⟨5, 223, 4, 4, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03028. -/
noncomputable def v03028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 243 ⟨5, 223, 4, 4, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03029. -/
noncomputable def v03029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 244 ⟨5, 223, 4, 4, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03030. -/
noncomputable def v03030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 245 ⟨5, 223, 4, 4, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03031. -/
noncomputable def v03031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 246 ⟨5, 223, 4, 4, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03032. -/
noncomputable def v03032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 247 ⟨5, 223, 4, 4, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03033. -/
noncomputable def v03033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 248 ⟨5, 223, 4, 4, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03034. -/
noncomputable def v03034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 249 ⟨5, 223, 4, 6, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03035. -/
noncomputable def v03035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 250 ⟨5, 223, 4, 6, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03036. -/
noncomputable def v03036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 251 ⟨5, 223, 4, 6, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03037. -/
noncomputable def v03037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 252 ⟨5, 223, 4, 6, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03038. -/
noncomputable def v03038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 253 ⟨5, 223, 4, 6, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03039. -/
noncomputable def v03039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 254 ⟨5, 223, 4, 6, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03040. -/
noncomputable def v03040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 255 ⟨5, 223, 4, 6, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03041. -/
noncomputable def v03041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 256 ⟨5, 223, 4, 6, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03042. -/
noncomputable def v03042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 257 ⟨5, 223, 4, 6, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03043. -/
noncomputable def v03043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 258 ⟨5, 223, 4, 6, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03044. -/
noncomputable def v03044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 259 ⟨5, 223, 4, 6, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03045. -/
noncomputable def v03045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 260 ⟨5, 223, 4, 6, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03046. -/
noncomputable def v03046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 261 ⟨5, 223, 4, 6, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03047. -/
noncomputable def v03047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 262 ⟨5, 223, 4, 6, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03048. -/
noncomputable def v03048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 263 ⟨5, 223, 4, 6, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03049. -/
noncomputable def v03049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 264 ⟨5, 223, 4, 6, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03050. -/
noncomputable def v03050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 265 ⟨5, 223, 4, 6, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03051. -/
noncomputable def v03051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 266 ⟨5, 223, 4, 6, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03052. -/
noncomputable def v03052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 267 ⟨5, 223, 4, 6, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03053. -/
noncomputable def v03053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 268 ⟨5, 223, 4, 6, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03054. -/
noncomputable def v03054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 269 ⟨5, 223, 4, 6, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03055. -/
noncomputable def v03055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 270 ⟨5, 223, 6, 6, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03056. -/
noncomputable def v03056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 271 ⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03057. -/
noncomputable def v03057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 272 ⟨5, 223, 6, 6, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03058. -/
noncomputable def v03058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 273 ⟨5, 223, 6, 6, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03059. -/
noncomputable def v03059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 274 ⟨5, 223, 6, 6, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03060. -/
noncomputable def v03060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 275 ⟨5, 223, 6, 6, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03061. -/
noncomputable def v03061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 276 ⟨5, 223, 6, 6, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03062. -/
noncomputable def v03062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 277 ⟨5, 223, 6, 6, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03063. -/
noncomputable def v03063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 278 ⟨5, 223, 6, 6, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03064. -/
noncomputable def v03064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 279 ⟨5, 223, 6, 6, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03065. -/
noncomputable def v03065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 280 ⟨5, 223, 6, 6, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03066. -/
noncomputable def v03066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 281 ⟨5, 223, 6, 6, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03067. -/
noncomputable def v03067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 282 ⟨5, 223, 6, 6, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03068. -/
noncomputable def v03068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 283 ⟨5, 223, 6, 6, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03069. -/
noncomputable def v03069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 284 ⟨5, 223, 6, 6, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03070. -/
noncomputable def v03070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 285 ⟨5, 223, 6, 6, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03071. -/
noncomputable def v03071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 286 ⟨5, 223, 6, 6, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03072. -/
noncomputable def v03072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 287 ⟨5, 223, 6, 6, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03073. -/
noncomputable def v03073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 288 ⟨5, 223, 6, 6, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03074. -/
noncomputable def v03074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 289 ⟨5, 223, 6, 6, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03075. -/
noncomputable def v03075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 290 ⟨5, 223, 6, 6, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03076. -/
noncomputable def v03076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 291 ⟨5, 223, 6, 7, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03077. -/
noncomputable def v03077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 292 ⟨5, 223, 6, 7, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03078. -/
noncomputable def v03078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 293 ⟨5, 223, 6, 7, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03079. -/
noncomputable def v03079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 294 ⟨5, 223, 6, 7, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03080. -/
noncomputable def v03080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 295 ⟨5, 223, 6, 7, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03081. -/
noncomputable def v03081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 296 ⟨5, 223, 6, 7, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03082. -/
noncomputable def v03082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 297 ⟨5, 223, 6, 7, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03083. -/
noncomputable def v03083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 298 ⟨5, 223, 6, 7, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03084. -/
noncomputable def v03084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 299 ⟨5, 223, 6, 7, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03085. -/
noncomputable def v03085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 300 ⟨5, 223, 6, 7, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03086. -/
noncomputable def v03086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 301 ⟨5, 223, 6, 7, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03087. -/
noncomputable def v03087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 302 ⟨5, 223, 6, 7, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03088. -/
noncomputable def v03088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys223
    EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid 303 ⟨5, 223, 6, 7, #[2, 0, 0, 0, 0]⟩
    rfl
end EN.Certificate.SharedKeys
