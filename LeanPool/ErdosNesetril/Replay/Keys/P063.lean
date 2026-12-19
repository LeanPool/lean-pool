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
/-- The canonical keys on 7 active vertices and adjacency mask 113975. -/
noncomputable def group7Mask113975 : List PatternKey := [⟨7, 113975, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 113975, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113975, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113975, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113975, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113975, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113975, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113975, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113975, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113975, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113975, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113975, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113975, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113975, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113975, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113975, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113975, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113975, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113975, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113975, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113975, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113975, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113975, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113975, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113975, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113975, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_113975_valid : ∀ k ∈ group7Mask113975, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (113975 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 38395. -/
noncomputable def v38395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 0 ⟨7, 113975, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38396. -/
noncomputable def v38396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 1 ⟨7, 113975, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38397. -/
noncomputable def v38397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 2 ⟨7, 113975, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38398. -/
noncomputable def v38398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 3 ⟨7, 113975, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38399. -/
noncomputable def v38399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 4 ⟨7, 113975, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38400. -/
noncomputable def v38400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 5 ⟨7, 113975, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38401. -/
noncomputable def v38401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 6 ⟨7, 113975, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38402. -/
noncomputable def v38402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 7 ⟨7, 113975, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38403. -/
noncomputable def v38403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 8 ⟨7, 113975, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38404. -/
noncomputable def v38404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 9 ⟨7, 113975, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38405. -/
noncomputable def v38405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 10 ⟨7, 113975, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38406. -/
noncomputable def v38406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 11 ⟨7, 113975, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38407. -/
noncomputable def v38407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 12 ⟨7, 113975, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38408. -/
noncomputable def v38408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 13 ⟨7, 113975, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38409. -/
noncomputable def v38409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 14 ⟨7, 113975, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38410. -/
noncomputable def v38410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 15 ⟨7, 113975, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38411. -/
noncomputable def v38411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 16 ⟨7, 113975, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38412. -/
noncomputable def v38412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 17 ⟨7, 113975, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38413. -/
noncomputable def v38413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 18 ⟨7, 113975, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38414. -/
noncomputable def v38414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 19 ⟨7, 113975, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38415. -/
noncomputable def v38415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 20 ⟨7, 113975, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38416. -/
noncomputable def v38416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 21 ⟨7, 113975, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38417. -/
noncomputable def v38417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 22 ⟨7, 113975, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38418. -/
noncomputable def v38418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 23 ⟨7, 113975, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38419. -/
noncomputable def v38419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 24 ⟨7, 113975, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38420. -/
noncomputable def v38420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 25 ⟨7, 113975, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38421. -/
noncomputable def v38421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 26 ⟨7, 113975, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38422. -/
noncomputable def v38422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 27 ⟨7, 113975, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38423. -/
noncomputable def v38423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 28 ⟨7, 113975, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38424. -/
noncomputable def v38424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 29 ⟨7, 113975, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38425. -/
noncomputable def v38425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 30 ⟨7, 113975, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38426. -/
noncomputable def v38426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 31 ⟨7, 113975, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38427. -/
noncomputable def v38427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 32 ⟨7, 113975, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38428. -/
noncomputable def v38428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 33 ⟨7, 113975, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38429. -/
noncomputable def v38429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 34 ⟨7, 113975, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38430. -/
noncomputable def v38430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 35 ⟨7, 113975, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38431. -/
noncomputable def v38431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 36 ⟨7, 113975, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38432. -/
noncomputable def v38432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 37 ⟨7, 113975, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38433. -/
noncomputable def v38433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 38 ⟨7, 113975, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38434. -/
noncomputable def v38434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 39 ⟨7, 113975, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38435. -/
noncomputable def v38435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 40 ⟨7, 113975, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38436. -/
noncomputable def v38436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 41 ⟨7, 113975, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38437. -/
noncomputable def v38437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 42 ⟨7, 113975, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38438. -/
noncomputable def v38438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 43 ⟨7, 113975, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38439. -/
noncomputable def v38439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 44 ⟨7, 113975, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38440. -/
noncomputable def v38440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 45 ⟨7, 113975, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38441. -/
noncomputable def v38441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 46 ⟨7, 113975, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38442. -/
noncomputable def v38442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 47 ⟨7, 113975, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38443. -/
noncomputable def v38443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 48 ⟨7, 113975, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38444. -/
noncomputable def v38444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 49 ⟨7, 113975, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38445. -/
noncomputable def v38445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113975 group7_113975_valid 50 ⟨7, 113975, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 113977. -/
noncomputable def group7Mask113977 : List PatternKey := [⟨7, 113977, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 113977, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113977, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113977, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113977, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113977, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113977, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113977, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113977, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113977, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113977, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113977, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113977, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113977, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113977, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113977, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113977, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113977, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113977, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113977, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113977, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113977, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113977, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113977, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113977, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_113977_valid : ∀ k ∈ group7Mask113977, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (113977 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 38446. -/
noncomputable def v38446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 0 ⟨7, 113977, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38447. -/
noncomputable def v38447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 1 ⟨7, 113977, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38448. -/
noncomputable def v38448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 2 ⟨7, 113977, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38449. -/
noncomputable def v38449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 3 ⟨7, 113977, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38450. -/
noncomputable def v38450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 4 ⟨7, 113977, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38451. -/
noncomputable def v38451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 5 ⟨7, 113977, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38452. -/
noncomputable def v38452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 6 ⟨7, 113977, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38453. -/
noncomputable def v38453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 7 ⟨7, 113977, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38454. -/
noncomputable def v38454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 8 ⟨7, 113977, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38455. -/
noncomputable def v38455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 9 ⟨7, 113977, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38456. -/
noncomputable def v38456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 10 ⟨7, 113977, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38457. -/
noncomputable def v38457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 11 ⟨7, 113977, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38458. -/
noncomputable def v38458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 12 ⟨7, 113977, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38459. -/
noncomputable def v38459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 13 ⟨7, 113977, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38460. -/
noncomputable def v38460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 14 ⟨7, 113977, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38461. -/
noncomputable def v38461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 15 ⟨7, 113977, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38462. -/
noncomputable def v38462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 16 ⟨7, 113977, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38463. -/
noncomputable def v38463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 17 ⟨7, 113977, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38464. -/
noncomputable def v38464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 18 ⟨7, 113977, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38465. -/
noncomputable def v38465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 19 ⟨7, 113977, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38466. -/
noncomputable def v38466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 20 ⟨7, 113977, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38467. -/
noncomputable def v38467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 21 ⟨7, 113977, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38468. -/
noncomputable def v38468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 22 ⟨7, 113977, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38469. -/
noncomputable def v38469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 23 ⟨7, 113977, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38470. -/
noncomputable def v38470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 24 ⟨7, 113977, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38471. -/
noncomputable def v38471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 25 ⟨7, 113977, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38472. -/
noncomputable def v38472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 26 ⟨7, 113977, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38473. -/
noncomputable def v38473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 27 ⟨7, 113977, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38474. -/
noncomputable def v38474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 28 ⟨7, 113977, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38475. -/
noncomputable def v38475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 29 ⟨7, 113977, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38476. -/
noncomputable def v38476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 30 ⟨7, 113977, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38477. -/
noncomputable def v38477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 31 ⟨7, 113977, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38478. -/
noncomputable def v38478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 32 ⟨7, 113977, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38479. -/
noncomputable def v38479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 33 ⟨7, 113977, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38480. -/
noncomputable def v38480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 34 ⟨7, 113977, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38481. -/
noncomputable def v38481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 35 ⟨7, 113977, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38482. -/
noncomputable def v38482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 36 ⟨7, 113977, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38483. -/
noncomputable def v38483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 37 ⟨7, 113977, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38484. -/
noncomputable def v38484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 38 ⟨7, 113977, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38485. -/
noncomputable def v38485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 39 ⟨7, 113977, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38486. -/
noncomputable def v38486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 40 ⟨7, 113977, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38487. -/
noncomputable def v38487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 41 ⟨7, 113977, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38488. -/
noncomputable def v38488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 42 ⟨7, 113977, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38489. -/
noncomputable def v38489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 43 ⟨7, 113977, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38490. -/
noncomputable def v38490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 44 ⟨7, 113977, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38491. -/
noncomputable def v38491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 45 ⟨7, 113977, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38492. -/
noncomputable def v38492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 46 ⟨7, 113977, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38493. -/
noncomputable def v38493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113977 group7_113977_valid 47 ⟨7, 113977, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 113978. -/
noncomputable def group7Mask113978 : List PatternKey := [⟨7, 113978, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 113978, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113978, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113978, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113978, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113978, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113978, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113978, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113978, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113978, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113978, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113978, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113978, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113978, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113978, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113978, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113978, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113978, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113978, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113978, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_113978_valid : ∀ k ∈ group7Mask113978, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (113978 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 38494. -/
noncomputable def v38494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 0 ⟨7, 113978, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38495. -/
noncomputable def v38495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 1 ⟨7, 113978, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38496. -/
noncomputable def v38496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 2 ⟨7, 113978, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38497. -/
noncomputable def v38497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 3 ⟨7, 113978, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38498. -/
noncomputable def v38498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 4 ⟨7, 113978, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38499. -/
noncomputable def v38499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 5 ⟨7, 113978, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38500. -/
noncomputable def v38500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 6 ⟨7, 113978, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38501. -/
noncomputable def v38501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 7 ⟨7, 113978, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38502. -/
noncomputable def v38502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 8 ⟨7, 113978, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38503. -/
noncomputable def v38503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 9 ⟨7, 113978, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38504. -/
noncomputable def v38504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 10 ⟨7, 113978, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38505. -/
noncomputable def v38505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 11 ⟨7, 113978, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38506. -/
noncomputable def v38506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 12 ⟨7, 113978, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38507. -/
noncomputable def v38507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 13 ⟨7, 113978, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38508. -/
noncomputable def v38508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 14 ⟨7, 113978, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38509. -/
noncomputable def v38509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 15 ⟨7, 113978, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38510. -/
noncomputable def v38510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 16 ⟨7, 113978, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38511. -/
noncomputable def v38511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 17 ⟨7, 113978, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38512. -/
noncomputable def v38512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 18 ⟨7, 113978, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38513. -/
noncomputable def v38513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 19 ⟨7, 113978, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38514. -/
noncomputable def v38514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 20 ⟨7, 113978, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38515. -/
noncomputable def v38515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 21 ⟨7, 113978, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38516. -/
noncomputable def v38516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 22 ⟨7, 113978, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38517. -/
noncomputable def v38517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 23 ⟨7, 113978, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38518. -/
noncomputable def v38518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 24 ⟨7, 113978, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38519. -/
noncomputable def v38519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 25 ⟨7, 113978, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38520. -/
noncomputable def v38520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 26 ⟨7, 113978, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38521. -/
noncomputable def v38521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 27 ⟨7, 113978, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38522. -/
noncomputable def v38522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 28 ⟨7, 113978, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38523. -/
noncomputable def v38523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 29 ⟨7, 113978, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38524. -/
noncomputable def v38524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 30 ⟨7, 113978, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38525. -/
noncomputable def v38525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 31 ⟨7, 113978, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38526. -/
noncomputable def v38526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 32 ⟨7, 113978, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38527. -/
noncomputable def v38527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 33 ⟨7, 113978, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38528. -/
noncomputable def v38528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 34 ⟨7, 113978, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38529. -/
noncomputable def v38529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 35 ⟨7, 113978, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38530. -/
noncomputable def v38530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 36 ⟨7, 113978, 11, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38531. -/
noncomputable def v38531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113978 group7_113978_valid 37 ⟨7, 113978, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 113979. -/
noncomputable def group7Mask113979 : List PatternKey := [⟨7, 113979, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 113979, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113979, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_113979_valid : ∀ k ∈ group7Mask113979, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (113979 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 38532. -/
noncomputable def v38532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 0 ⟨7, 113979, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38533. -/
noncomputable def v38533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 1 ⟨7, 113979, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38534. -/
noncomputable def v38534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 2 ⟨7, 113979, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38535. -/
noncomputable def v38535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 3 ⟨7, 113979, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38536. -/
noncomputable def v38536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 4 ⟨7, 113979, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38537. -/
noncomputable def v38537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 5 ⟨7, 113979, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38538. -/
noncomputable def v38538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 6 ⟨7, 113979, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38539. -/
noncomputable def v38539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 7 ⟨7, 113979, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38540. -/
noncomputable def v38540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 8 ⟨7, 113979, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38541. -/
noncomputable def v38541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 9 ⟨7, 113979, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38542. -/
noncomputable def v38542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 10 ⟨7, 113979, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38543. -/
noncomputable def v38543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 11 ⟨7, 113979, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38544. -/
noncomputable def v38544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 12 ⟨7, 113979, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38545. -/
noncomputable def v38545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 13 ⟨7, 113979, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38546. -/
noncomputable def v38546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 14 ⟨7, 113979, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38547. -/
noncomputable def v38547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 15 ⟨7, 113979, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38548. -/
noncomputable def v38548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 16 ⟨7, 113979, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38549. -/
noncomputable def v38549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 17 ⟨7, 113979, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38550. -/
noncomputable def v38550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 18 ⟨7, 113979, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38551. -/
noncomputable def v38551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 19 ⟨7, 113979, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38552. -/
noncomputable def v38552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 20 ⟨7, 113979, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38553. -/
noncomputable def v38553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 21 ⟨7, 113979, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38554. -/
noncomputable def v38554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 22 ⟨7, 113979, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38555. -/
noncomputable def v38555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 23 ⟨7, 113979, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38556. -/
noncomputable def v38556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 24 ⟨7, 113979, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38557. -/
noncomputable def v38557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 25 ⟨7, 113979, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38558. -/
noncomputable def v38558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 26 ⟨7, 113979, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38559. -/
noncomputable def v38559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 27 ⟨7, 113979, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38560. -/
noncomputable def v38560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 28 ⟨7, 113979, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38561. -/
noncomputable def v38561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 29 ⟨7, 113979, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38562. -/
noncomputable def v38562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 30 ⟨7, 113979, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38563. -/
noncomputable def v38563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 31 ⟨7, 113979, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38564. -/
noncomputable def v38564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 32 ⟨7, 113979, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38565. -/
noncomputable def v38565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 33 ⟨7, 113979, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38566. -/
noncomputable def v38566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 34 ⟨7, 113979, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38567. -/
noncomputable def v38567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 35 ⟨7, 113979, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38568. -/
noncomputable def v38568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 36 ⟨7, 113979, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38569. -/
noncomputable def v38569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 37 ⟨7, 113979, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38570. -/
noncomputable def v38570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 38 ⟨7, 113979, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38571. -/
noncomputable def v38571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 39 ⟨7, 113979, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38572. -/
noncomputable def v38572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 40 ⟨7, 113979, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38573. -/
noncomputable def v38573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 41 ⟨7, 113979, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38574. -/
noncomputable def v38574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 42 ⟨7, 113979, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38575. -/
noncomputable def v38575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 43 ⟨7, 113979, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38576. -/
noncomputable def v38576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 44 ⟨7, 113979, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38577. -/
noncomputable def v38577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 45 ⟨7, 113979, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38578. -/
noncomputable def v38578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 46 ⟨7, 113979, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38579. -/
noncomputable def v38579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 47 ⟨7, 113979, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38580. -/
noncomputable def v38580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 48 ⟨7, 113979, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38581. -/
noncomputable def v38581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 49 ⟨7, 113979, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38582. -/
noncomputable def v38582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 50 ⟨7, 113979, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38583. -/
noncomputable def v38583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 51 ⟨7, 113979, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38584. -/
noncomputable def v38584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 52 ⟨7, 113979, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38585. -/
noncomputable def v38585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 53 ⟨7, 113979, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38586. -/
noncomputable def v38586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 54 ⟨7, 113979, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38587. -/
noncomputable def v38587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 55 ⟨7, 113979, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38588. -/
noncomputable def v38588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 56 ⟨7, 113979, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38589. -/
noncomputable def v38589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 57 ⟨7, 113979, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38590. -/
noncomputable def v38590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 58 ⟨7, 113979, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38591. -/
noncomputable def v38591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 59 ⟨7, 113979, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38592. -/
noncomputable def v38592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 60 ⟨7, 113979, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38593. -/
noncomputable def v38593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 61 ⟨7, 113979, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38594. -/
noncomputable def v38594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 62 ⟨7, 113979, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38595. -/
noncomputable def v38595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 63 ⟨7, 113979, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38596. -/
noncomputable def v38596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 64 ⟨7, 113979, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38597. -/
noncomputable def v38597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 65 ⟨7, 113979, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38598. -/
noncomputable def v38598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 66 ⟨7, 113979, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38599. -/
noncomputable def v38599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 67 ⟨7, 113979, 11, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38600. -/
noncomputable def v38600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 68 ⟨7, 113979, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38601. -/
noncomputable def v38601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 69 ⟨7, 113979, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38602. -/
noncomputable def v38602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 70 ⟨7, 113979, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38603. -/
noncomputable def v38603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 71 ⟨7, 113979, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38604. -/
noncomputable def v38604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 72 ⟨7, 113979, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38605. -/
noncomputable def v38605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 73 ⟨7, 113979, 13, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38606. -/
noncomputable def v38606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 74 ⟨7, 113979, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38607. -/
noncomputable def v38607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 75 ⟨7, 113979, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38608. -/
noncomputable def v38608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 76 ⟨7, 113979, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38609. -/
noncomputable def v38609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113979 group7_113979_valid 77 ⟨7, 113979, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 113982. -/
noncomputable def group7Mask113982 : List PatternKey := [⟨7, 113982, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 113982, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113982, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113982, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113982, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113982, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113982, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113982, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113982, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113982, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113982, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113982, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113982, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113982, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113982, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113982, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113982, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113982, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113982, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113982, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113982, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113982, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113982, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113982, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113982, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_113982_valid : ∀ k ∈ group7Mask113982, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (113982 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 38610. -/
noncomputable def v38610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 0 ⟨7, 113982, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38611. -/
noncomputable def v38611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 1 ⟨7, 113982, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38612. -/
noncomputable def v38612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 2 ⟨7, 113982, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38613. -/
noncomputable def v38613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 3 ⟨7, 113982, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38614. -/
noncomputable def v38614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 4 ⟨7, 113982, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38615. -/
noncomputable def v38615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 5 ⟨7, 113982, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38616. -/
noncomputable def v38616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 6 ⟨7, 113982, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38617. -/
noncomputable def v38617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 7 ⟨7, 113982, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38618. -/
noncomputable def v38618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 8 ⟨7, 113982, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38619. -/
noncomputable def v38619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 9 ⟨7, 113982, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38620. -/
noncomputable def v38620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 10 ⟨7, 113982, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38621. -/
noncomputable def v38621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 11 ⟨7, 113982, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38622. -/
noncomputable def v38622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 12 ⟨7, 113982, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38623. -/
noncomputable def v38623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 13 ⟨7, 113982, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38624. -/
noncomputable def v38624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 14 ⟨7, 113982, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38625. -/
noncomputable def v38625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 15 ⟨7, 113982, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38626. -/
noncomputable def v38626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 16 ⟨7, 113982, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38627. -/
noncomputable def v38627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 17 ⟨7, 113982, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38628. -/
noncomputable def v38628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 18 ⟨7, 113982, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38629. -/
noncomputable def v38629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 19 ⟨7, 113982, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38630. -/
noncomputable def v38630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 20 ⟨7, 113982, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38631. -/
noncomputable def v38631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 21 ⟨7, 113982, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38632. -/
noncomputable def v38632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 22 ⟨7, 113982, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38633. -/
noncomputable def v38633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 23 ⟨7, 113982, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38634. -/
noncomputable def v38634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 24 ⟨7, 113982, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38635. -/
noncomputable def v38635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 25 ⟨7, 113982, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38636. -/
noncomputable def v38636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 26 ⟨7, 113982, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38637. -/
noncomputable def v38637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 27 ⟨7, 113982, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38638. -/
noncomputable def v38638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 28 ⟨7, 113982, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38639. -/
noncomputable def v38639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 29 ⟨7, 113982, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38640. -/
noncomputable def v38640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 30 ⟨7, 113982, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38641. -/
noncomputable def v38641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 31 ⟨7, 113982, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38642. -/
noncomputable def v38642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 32 ⟨7, 113982, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38643. -/
noncomputable def v38643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 33 ⟨7, 113982, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38644. -/
noncomputable def v38644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 34 ⟨7, 113982, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38645. -/
noncomputable def v38645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 35 ⟨7, 113982, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38646. -/
noncomputable def v38646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 36 ⟨7, 113982, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38647. -/
noncomputable def v38647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 37 ⟨7, 113982, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38648. -/
noncomputable def v38648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 38 ⟨7, 113982, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38649. -/
noncomputable def v38649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 39 ⟨7, 113982, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38650. -/
noncomputable def v38650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 40 ⟨7, 113982, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38651. -/
noncomputable def v38651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 41 ⟨7, 113982, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38652. -/
noncomputable def v38652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 42 ⟨7, 113982, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38653. -/
noncomputable def v38653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 43 ⟨7, 113982, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38654. -/
noncomputable def v38654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 44 ⟨7, 113982, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38655. -/
noncomputable def v38655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 45 ⟨7, 113982, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38656. -/
noncomputable def v38656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 46 ⟨7, 113982, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38657. -/
noncomputable def v38657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 47 ⟨7, 113982, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38658. -/
noncomputable def v38658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 48 ⟨7, 113982, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38659. -/
noncomputable def v38659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 49 ⟨7, 113982, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38660. -/
noncomputable def v38660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113982 group7_113982_valid 50 ⟨7, 113982, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 113983. -/
noncomputable def group7Mask113983 : List PatternKey := [⟨7, 113983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 113983, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113983, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113983, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113983, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113983, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113983, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113983, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113983, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113983, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113983, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113983, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113983, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113983, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113983, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113983, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113983, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113983, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113983, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113983, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113983, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113983, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113983, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113983, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113983, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113983, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113983, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113983, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113983, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113983, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    113983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_113983_valid : ∀ k ∈ group7Mask113983, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (113983 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 38661. -/
noncomputable def v38661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 0 ⟨7, 113983, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38662. -/
noncomputable def v38662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 1 ⟨7, 113983, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38663. -/
noncomputable def v38663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 2 ⟨7, 113983, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38664. -/
noncomputable def v38664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 3 ⟨7, 113983, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38665. -/
noncomputable def v38665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 4 ⟨7, 113983, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38666. -/
noncomputable def v38666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 5 ⟨7, 113983, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38667. -/
noncomputable def v38667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 6 ⟨7, 113983, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38668. -/
noncomputable def v38668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 7 ⟨7, 113983, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38669. -/
noncomputable def v38669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 8 ⟨7, 113983, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38670. -/
noncomputable def v38670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 9 ⟨7, 113983, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38671. -/
noncomputable def v38671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 10 ⟨7, 113983, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38672. -/
noncomputable def v38672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 11 ⟨7, 113983, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38673. -/
noncomputable def v38673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 12 ⟨7, 113983, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38674. -/
noncomputable def v38674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 13 ⟨7, 113983, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38675. -/
noncomputable def v38675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 14 ⟨7, 113983, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38676. -/
noncomputable def v38676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 15 ⟨7, 113983, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38677. -/
noncomputable def v38677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 16 ⟨7, 113983, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38678. -/
noncomputable def v38678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 17 ⟨7, 113983, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38679. -/
noncomputable def v38679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 18 ⟨7, 113983, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38680. -/
noncomputable def v38680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 19 ⟨7, 113983, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38681. -/
noncomputable def v38681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 20 ⟨7, 113983, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38682. -/
noncomputable def v38682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 21 ⟨7, 113983, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38683. -/
noncomputable def v38683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 22 ⟨7, 113983, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38684. -/
noncomputable def v38684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 23 ⟨7, 113983, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38685. -/
noncomputable def v38685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 24 ⟨7, 113983, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38686. -/
noncomputable def v38686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 25 ⟨7, 113983, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38687. -/
noncomputable def v38687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 26 ⟨7, 113983, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38688. -/
noncomputable def v38688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 27 ⟨7, 113983, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38689. -/
noncomputable def v38689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 28 ⟨7, 113983, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38690. -/
noncomputable def v38690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 29 ⟨7, 113983, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38691. -/
noncomputable def v38691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 30 ⟨7, 113983, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38692. -/
noncomputable def v38692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 31 ⟨7, 113983, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38693. -/
noncomputable def v38693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 32 ⟨7, 113983, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38694. -/
noncomputable def v38694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 33 ⟨7, 113983, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38695. -/
noncomputable def v38695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 34 ⟨7, 113983, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38696. -/
noncomputable def v38696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 35 ⟨7, 113983, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38697. -/
noncomputable def v38697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 36 ⟨7, 113983, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38698. -/
noncomputable def v38698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 37 ⟨7, 113983, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38699. -/
noncomputable def v38699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 38 ⟨7, 113983, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38700. -/
noncomputable def v38700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 39 ⟨7, 113983, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38701. -/
noncomputable def v38701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 40 ⟨7, 113983, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38702. -/
noncomputable def v38702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 41 ⟨7, 113983, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38703. -/
noncomputable def v38703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 42 ⟨7, 113983, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38704. -/
noncomputable def v38704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 43 ⟨7, 113983, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38705. -/
noncomputable def v38705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 44 ⟨7, 113983, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38706. -/
noncomputable def v38706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 45 ⟨7, 113983, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38707. -/
noncomputable def v38707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 46 ⟨7, 113983, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38708. -/
noncomputable def v38708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 47 ⟨7, 113983, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38709. -/
noncomputable def v38709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 48 ⟨7, 113983, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38710. -/
noncomputable def v38710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 49 ⟨7, 113983, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38711. -/
noncomputable def v38711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 50 ⟨7, 113983, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38712. -/
noncomputable def v38712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 51 ⟨7, 113983, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38713. -/
noncomputable def v38713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 52 ⟨7, 113983, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38714. -/
noncomputable def v38714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 53 ⟨7, 113983, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38715. -/
noncomputable def v38715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 54 ⟨7, 113983, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38716. -/
noncomputable def v38716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 55 ⟨7, 113983, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38717. -/
noncomputable def v38717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 56 ⟨7, 113983, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38718. -/
noncomputable def v38718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 57 ⟨7, 113983, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38719. -/
noncomputable def v38719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 58 ⟨7, 113983, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38720. -/
noncomputable def v38720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 59 ⟨7, 113983, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38721. -/
noncomputable def v38721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask113983 group7_113983_valid 60 ⟨7, 113983, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114029. -/
noncomputable def group7Mask114029 : List PatternKey := [⟨7, 114029, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114029, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114029, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114029, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114029, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114029, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114029, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114029, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114029, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114029, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114029, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114029, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114029, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114029, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114029, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114029, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114029, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114029, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114029, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114029, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114029, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114029, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114029, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114029, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114029, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114029_valid : ∀ k ∈ group7Mask114029, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114029 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 38722. -/
noncomputable def v38722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114029 group7_114029_valid 0 ⟨7, 114029, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38723. -/
noncomputable def v38723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114029 group7_114029_valid 1 ⟨7, 114029, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38724. -/
noncomputable def v38724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114029 group7_114029_valid 2 ⟨7, 114029, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38725. -/
noncomputable def v38725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114029 group7_114029_valid 3 ⟨7, 114029, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38726. -/
noncomputable def v38726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114029 group7_114029_valid 4 ⟨7, 114029, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38727. -/
noncomputable def v38727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114029 group7_114029_valid 5 ⟨7, 114029, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38728. -/
noncomputable def v38728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114029 group7_114029_valid 6 ⟨7, 114029, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38729. -/
noncomputable def v38729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114029 group7_114029_valid 7 ⟨7, 114029, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38730. -/
noncomputable def v38730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114029 group7_114029_valid 8 ⟨7, 114029, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38731. -/
noncomputable def v38731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114029 group7_114029_valid 9 ⟨7, 114029, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38732. -/
noncomputable def v38732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114029 group7_114029_valid 10 ⟨7, 114029, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38733. -/
noncomputable def v38733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114029 group7_114029_valid 11 ⟨7, 114029, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38734. -/
noncomputable def v38734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114029 group7_114029_valid 12 ⟨7, 114029, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38735. -/
noncomputable def v38735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114029 group7_114029_valid 13 ⟨7, 114029, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38736. -/
noncomputable def v38736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114029 group7_114029_valid 14 ⟨7, 114029, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38737. -/
noncomputable def v38737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114029 group7_114029_valid 15 ⟨7, 114029, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38738. -/
noncomputable def v38738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114029 group7_114029_valid 16 ⟨7, 114029, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38739. -/
noncomputable def v38739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114029 group7_114029_valid 17 ⟨7, 114029, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38740. -/
noncomputable def v38740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114029 group7_114029_valid 18 ⟨7, 114029, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38741. -/
noncomputable def v38741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114029 group7_114029_valid 19 ⟨7, 114029, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38742. -/
noncomputable def v38742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114029 group7_114029_valid 20 ⟨7, 114029, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38743. -/
noncomputable def v38743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114029 group7_114029_valid 21 ⟨7, 114029, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38744. -/
noncomputable def v38744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114029 group7_114029_valid 22 ⟨7, 114029, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38745. -/
noncomputable def v38745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114029 group7_114029_valid 23 ⟨7, 114029, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38746. -/
noncomputable def v38746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114029 group7_114029_valid 24 ⟨7, 114029, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114031. -/
noncomputable def group7Mask114031 : List PatternKey := [⟨7, 114031, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114031, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114031, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114031, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114031, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114031, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114031, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114031, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114031, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114031, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114031, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114031, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114031, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114031, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114031, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114031, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114031, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114031, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114031, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114031, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114031, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114031, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114031, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114031, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114031, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114031, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114031, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114031, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114031, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114031, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114031, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114031, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114031, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114031, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114031, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114031, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114031, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114031, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114031, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114031, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114031, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114031, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114031, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114031, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114031, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114031, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114031, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114031, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114031_valid : ∀ k ∈ group7Mask114031, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114031 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 38747. -/
noncomputable def v38747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 0 ⟨7, 114031, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38748. -/
noncomputable def v38748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 1 ⟨7, 114031, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38749. -/
noncomputable def v38749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 2 ⟨7, 114031, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38750. -/
noncomputable def v38750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 3 ⟨7, 114031, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38751. -/
noncomputable def v38751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 4 ⟨7, 114031, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38752. -/
noncomputable def v38752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 5 ⟨7, 114031, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38753. -/
noncomputable def v38753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 6 ⟨7, 114031, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38754. -/
noncomputable def v38754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 7 ⟨7, 114031, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38755. -/
noncomputable def v38755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 8 ⟨7, 114031, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38756. -/
noncomputable def v38756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 9 ⟨7, 114031, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38757. -/
noncomputable def v38757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 10 ⟨7, 114031, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38758. -/
noncomputable def v38758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 11 ⟨7, 114031, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38759. -/
noncomputable def v38759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 12 ⟨7, 114031, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38760. -/
noncomputable def v38760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 13 ⟨7, 114031, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38761. -/
noncomputable def v38761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 14 ⟨7, 114031, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38762. -/
noncomputable def v38762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 15 ⟨7, 114031, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38763. -/
noncomputable def v38763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 16 ⟨7, 114031, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38764. -/
noncomputable def v38764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 17 ⟨7, 114031, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38765. -/
noncomputable def v38765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 18 ⟨7, 114031, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38766. -/
noncomputable def v38766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 19 ⟨7, 114031, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38767. -/
noncomputable def v38767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 20 ⟨7, 114031, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38768. -/
noncomputable def v38768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 21 ⟨7, 114031, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38769. -/
noncomputable def v38769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 22 ⟨7, 114031, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38770. -/
noncomputable def v38770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 23 ⟨7, 114031, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38771. -/
noncomputable def v38771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 24 ⟨7, 114031, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38772. -/
noncomputable def v38772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 25 ⟨7, 114031, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38773. -/
noncomputable def v38773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 26 ⟨7, 114031, 2, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38774. -/
noncomputable def v38774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 27 ⟨7, 114031, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38775. -/
noncomputable def v38775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 28 ⟨7, 114031, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38776. -/
noncomputable def v38776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 29 ⟨7, 114031, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38777. -/
noncomputable def v38777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 30 ⟨7, 114031, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38778. -/
noncomputable def v38778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 31 ⟨7, 114031, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38779. -/
noncomputable def v38779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 32 ⟨7, 114031, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38780. -/
noncomputable def v38780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 33 ⟨7, 114031, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38781. -/
noncomputable def v38781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 34 ⟨7, 114031, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38782. -/
noncomputable def v38782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 35 ⟨7, 114031, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38783. -/
noncomputable def v38783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 36 ⟨7, 114031, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38784. -/
noncomputable def v38784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 37 ⟨7, 114031, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38785. -/
noncomputable def v38785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 38 ⟨7, 114031, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38786. -/
noncomputable def v38786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 39 ⟨7, 114031, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38787. -/
noncomputable def v38787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 40 ⟨7, 114031, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38788. -/
noncomputable def v38788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 41 ⟨7, 114031, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38789. -/
noncomputable def v38789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 42 ⟨7, 114031, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38790. -/
noncomputable def v38790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 43 ⟨7, 114031, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38791. -/
noncomputable def v38791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 44 ⟨7, 114031, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38792. -/
noncomputable def v38792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 45 ⟨7, 114031, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38793. -/
noncomputable def v38793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 46 ⟨7, 114031, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38794. -/
noncomputable def v38794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 47 ⟨7, 114031, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38795. -/
noncomputable def v38795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114031 group7_114031_valid 48 ⟨7, 114031, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114034. -/
noncomputable def group7Mask114034 : List PatternKey := [⟨7, 114034, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114034, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114034, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114034, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114034, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114034, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114034, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114034, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114034, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114034, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114034, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114034, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114034, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114034, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114034, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114034, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114034, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114034, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114034, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114034_valid : ∀ k ∈ group7Mask114034, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114034 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 38796. -/
noncomputable def v38796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 0 ⟨7, 114034, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38797. -/
noncomputable def v38797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 1 ⟨7, 114034, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38798. -/
noncomputable def v38798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 2 ⟨7, 114034, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38799. -/
noncomputable def v38799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 3 ⟨7, 114034, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38800. -/
noncomputable def v38800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 4 ⟨7, 114034, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38801. -/
noncomputable def v38801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 5 ⟨7, 114034, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38802. -/
noncomputable def v38802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 6 ⟨7, 114034, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38803. -/
noncomputable def v38803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 7 ⟨7, 114034, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38804. -/
noncomputable def v38804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 8 ⟨7, 114034, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38805. -/
noncomputable def v38805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 9 ⟨7, 114034, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38806. -/
noncomputable def v38806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 10 ⟨7, 114034, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38807. -/
noncomputable def v38807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 11 ⟨7, 114034, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38808. -/
noncomputable def v38808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 12 ⟨7, 114034, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38809. -/
noncomputable def v38809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 13 ⟨7, 114034, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38810. -/
noncomputable def v38810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 14 ⟨7, 114034, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38811. -/
noncomputable def v38811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 15 ⟨7, 114034, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38812. -/
noncomputable def v38812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 16 ⟨7, 114034, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38813. -/
noncomputable def v38813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 17 ⟨7, 114034, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38814. -/
noncomputable def v38814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 18 ⟨7, 114034, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38815. -/
noncomputable def v38815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 19 ⟨7, 114034, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38816. -/
noncomputable def v38816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 20 ⟨7, 114034, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38817. -/
noncomputable def v38817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 21 ⟨7, 114034, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38818. -/
noncomputable def v38818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 22 ⟨7, 114034, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38819. -/
noncomputable def v38819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 23 ⟨7, 114034, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38820. -/
noncomputable def v38820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 24 ⟨7, 114034, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38821. -/
noncomputable def v38821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 25 ⟨7, 114034, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38822. -/
noncomputable def v38822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 26 ⟨7, 114034, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38823. -/
noncomputable def v38823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 27 ⟨7, 114034, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38824. -/
noncomputable def v38824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 28 ⟨7, 114034, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38825. -/
noncomputable def v38825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 29 ⟨7, 114034, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38826. -/
noncomputable def v38826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 30 ⟨7, 114034, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38827. -/
noncomputable def v38827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 31 ⟨7, 114034, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38828. -/
noncomputable def v38828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 32 ⟨7, 114034, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38829. -/
noncomputable def v38829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 33 ⟨7, 114034, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38830. -/
noncomputable def v38830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 34 ⟨7, 114034, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38831. -/
noncomputable def v38831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114034 group7_114034_valid 35 ⟨7, 114034, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114035. -/
noncomputable def group7Mask114035 : List PatternKey := [⟨7, 114035, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114035, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114035, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114035, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114035, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114035, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114035, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114035, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114035, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114035, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114035, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114035, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114035, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114035, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114035, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114035, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114035, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114035, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114035, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114035, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114035, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114035, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114035_valid : ∀ k ∈ group7Mask114035, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114035 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 38832. -/
noncomputable def v38832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 0 ⟨7, 114035, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38833. -/
noncomputable def v38833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 1 ⟨7, 114035, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38834. -/
noncomputable def v38834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 2 ⟨7, 114035, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38835. -/
noncomputable def v38835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 3 ⟨7, 114035, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38836. -/
noncomputable def v38836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 4 ⟨7, 114035, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38837. -/
noncomputable def v38837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 5 ⟨7, 114035, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38838. -/
noncomputable def v38838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 6 ⟨7, 114035, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38839. -/
noncomputable def v38839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 7 ⟨7, 114035, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38840. -/
noncomputable def v38840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 8 ⟨7, 114035, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38841. -/
noncomputable def v38841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 9 ⟨7, 114035, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38842. -/
noncomputable def v38842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 10 ⟨7, 114035, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38843. -/
noncomputable def v38843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 11 ⟨7, 114035, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38844. -/
noncomputable def v38844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 12 ⟨7, 114035, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38845. -/
noncomputable def v38845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 13 ⟨7, 114035, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38846. -/
noncomputable def v38846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 14 ⟨7, 114035, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38847. -/
noncomputable def v38847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 15 ⟨7, 114035, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38848. -/
noncomputable def v38848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 16 ⟨7, 114035, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38849. -/
noncomputable def v38849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 17 ⟨7, 114035, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38850. -/
noncomputable def v38850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 18 ⟨7, 114035, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38851. -/
noncomputable def v38851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 19 ⟨7, 114035, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38852. -/
noncomputable def v38852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 20 ⟨7, 114035, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38853. -/
noncomputable def v38853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 21 ⟨7, 114035, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38854. -/
noncomputable def v38854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 22 ⟨7, 114035, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38855. -/
noncomputable def v38855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 23 ⟨7, 114035, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38856. -/
noncomputable def v38856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 24 ⟨7, 114035, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38857. -/
noncomputable def v38857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 25 ⟨7, 114035, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38858. -/
noncomputable def v38858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 26 ⟨7, 114035, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38859. -/
noncomputable def v38859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 27 ⟨7, 114035, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38860. -/
noncomputable def v38860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 28 ⟨7, 114035, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38861. -/
noncomputable def v38861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 29 ⟨7, 114035, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38862. -/
noncomputable def v38862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 30 ⟨7, 114035, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38863. -/
noncomputable def v38863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 31 ⟨7, 114035, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38864. -/
noncomputable def v38864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 32 ⟨7, 114035, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38865. -/
noncomputable def v38865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 33 ⟨7, 114035, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38866. -/
noncomputable def v38866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 34 ⟨7, 114035, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38867. -/
noncomputable def v38867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 35 ⟨7, 114035, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38868. -/
noncomputable def v38868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 36 ⟨7, 114035, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38869. -/
noncomputable def v38869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 37 ⟨7, 114035, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38870. -/
noncomputable def v38870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 38 ⟨7, 114035, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38871. -/
noncomputable def v38871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 39 ⟨7, 114035, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38872. -/
noncomputable def v38872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 40 ⟨7, 114035, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38873. -/
noncomputable def v38873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 41 ⟨7, 114035, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38874. -/
noncomputable def v38874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114035 group7_114035_valid 42 ⟨7, 114035, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114036. -/
noncomputable def group7Mask114036 : List PatternKey := [⟨7, 114036, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114036, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114036, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114036, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114036, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114036, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114036, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114036, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114036, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114036, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114036, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114036, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114036, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114036, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114036, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114036, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114036, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114036, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114036, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114036, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114036, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114036, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114036, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114036, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114036, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114036, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114036, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114036, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114036, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114036, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114036, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114036, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114036, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114036, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114036, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114036, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114036_valid : ∀ k ∈ group7Mask114036, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114036 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 38875. -/
noncomputable def v38875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 0 ⟨7, 114036, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38876. -/
noncomputable def v38876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 1 ⟨7, 114036, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38877. -/
noncomputable def v38877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 2 ⟨7, 114036, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38878. -/
noncomputable def v38878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 3 ⟨7, 114036, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38879. -/
noncomputable def v38879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 4 ⟨7, 114036, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38880. -/
noncomputable def v38880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 5 ⟨7, 114036, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38881. -/
noncomputable def v38881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 6 ⟨7, 114036, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38882. -/
noncomputable def v38882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 7 ⟨7, 114036, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38883. -/
noncomputable def v38883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 8 ⟨7, 114036, 2, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38884. -/
noncomputable def v38884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 9 ⟨7, 114036, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38885. -/
noncomputable def v38885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 10 ⟨7, 114036, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38886. -/
noncomputable def v38886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 11 ⟨7, 114036, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38887. -/
noncomputable def v38887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 12 ⟨7, 114036, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38888. -/
noncomputable def v38888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 13 ⟨7, 114036, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38889. -/
noncomputable def v38889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 14 ⟨7, 114036, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38890. -/
noncomputable def v38890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 15 ⟨7, 114036, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38891. -/
noncomputable def v38891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 16 ⟨7, 114036, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38892. -/
noncomputable def v38892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 17 ⟨7, 114036, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38893. -/
noncomputable def v38893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 18 ⟨7, 114036, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38894. -/
noncomputable def v38894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 19 ⟨7, 114036, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38895. -/
noncomputable def v38895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 20 ⟨7, 114036, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38896. -/
noncomputable def v38896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 21 ⟨7, 114036, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38897. -/
noncomputable def v38897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 22 ⟨7, 114036, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38898. -/
noncomputable def v38898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 23 ⟨7, 114036, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38899. -/
noncomputable def v38899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 24 ⟨7, 114036, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38900. -/
noncomputable def v38900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 25 ⟨7, 114036, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38901. -/
noncomputable def v38901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 26 ⟨7, 114036, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38902. -/
noncomputable def v38902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 27 ⟨7, 114036, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38903. -/
noncomputable def v38903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 28 ⟨7, 114036, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38904. -/
noncomputable def v38904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 29 ⟨7, 114036, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38905. -/
noncomputable def v38905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 30 ⟨7, 114036, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38906. -/
noncomputable def v38906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 31 ⟨7, 114036, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38907. -/
noncomputable def v38907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 32 ⟨7, 114036, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38908. -/
noncomputable def v38908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 33 ⟨7, 114036, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38909. -/
noncomputable def v38909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 34 ⟨7, 114036, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38910. -/
noncomputable def v38910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114036 group7_114036_valid 35 ⟨7, 114036, 13, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114037. -/
noncomputable def group7Mask114037 : List PatternKey := [⟨7, 114037, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114037, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114037, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114037, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114037, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114037, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114037, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114037, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114037, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114037, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114037, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114037, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114037, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114037, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114037, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114037, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114037, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114037, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114037, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114037, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114037, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114037, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114037, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114037, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114037, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114037, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114037, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114037, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114037, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114037, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114037, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114037, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114037, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114037, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114037, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114037, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114037, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114037, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114037, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114037, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114037, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114037, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114037, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114037_valid : ∀ k ∈ group7Mask114037, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114037 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 38911. -/
noncomputable def v38911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 0 ⟨7, 114037, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38912. -/
noncomputable def v38912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 1 ⟨7, 114037, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38913. -/
noncomputable def v38913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 2 ⟨7, 114037, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38914. -/
noncomputable def v38914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 3 ⟨7, 114037, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38915. -/
noncomputable def v38915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 4 ⟨7, 114037, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38916. -/
noncomputable def v38916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 5 ⟨7, 114037, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38917. -/
noncomputable def v38917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 6 ⟨7, 114037, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38918. -/
noncomputable def v38918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 7 ⟨7, 114037, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38919. -/
noncomputable def v38919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 8 ⟨7, 114037, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38920. -/
noncomputable def v38920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 9 ⟨7, 114037, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38921. -/
noncomputable def v38921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 10 ⟨7, 114037, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38922. -/
noncomputable def v38922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 11 ⟨7, 114037, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38923. -/
noncomputable def v38923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 12 ⟨7, 114037, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38924. -/
noncomputable def v38924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 13 ⟨7, 114037, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38925. -/
noncomputable def v38925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 14 ⟨7, 114037, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38926. -/
noncomputable def v38926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 15 ⟨7, 114037, 2, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38927. -/
noncomputable def v38927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 16 ⟨7, 114037, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38928. -/
noncomputable def v38928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 17 ⟨7, 114037, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38929. -/
noncomputable def v38929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 18 ⟨7, 114037, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38930. -/
noncomputable def v38930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 19 ⟨7, 114037, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38931. -/
noncomputable def v38931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 20 ⟨7, 114037, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38932. -/
noncomputable def v38932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 21 ⟨7, 114037, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38933. -/
noncomputable def v38933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 22 ⟨7, 114037, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38934. -/
noncomputable def v38934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 23 ⟨7, 114037, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38935. -/
noncomputable def v38935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 24 ⟨7, 114037, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38936. -/
noncomputable def v38936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 25 ⟨7, 114037, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38937. -/
noncomputable def v38937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 26 ⟨7, 114037, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38938. -/
noncomputable def v38938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 27 ⟨7, 114037, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38939. -/
noncomputable def v38939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 28 ⟨7, 114037, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38940. -/
noncomputable def v38940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 29 ⟨7, 114037, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38941. -/
noncomputable def v38941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 30 ⟨7, 114037, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38942. -/
noncomputable def v38942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 31 ⟨7, 114037, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38943. -/
noncomputable def v38943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 32 ⟨7, 114037, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38944. -/
noncomputable def v38944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 33 ⟨7, 114037, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38945. -/
noncomputable def v38945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 34 ⟨7, 114037, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38946. -/
noncomputable def v38946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 35 ⟨7, 114037, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38947. -/
noncomputable def v38947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 36 ⟨7, 114037, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38948. -/
noncomputable def v38948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 37 ⟨7, 114037, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38949. -/
noncomputable def v38949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 38 ⟨7, 114037, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38950. -/
noncomputable def v38950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 39 ⟨7, 114037, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38951. -/
noncomputable def v38951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 40 ⟨7, 114037, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38952. -/
noncomputable def v38952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 41 ⟨7, 114037, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38953. -/
noncomputable def v38953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114037 group7_114037_valid 42 ⟨7, 114037, 13, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114038. -/
noncomputable def group7Mask114038 : List PatternKey := [⟨7, 114038, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114038, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114038, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114038_valid : ∀ k ∈ group7Mask114038, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114038 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 38954. -/
noncomputable def v38954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 0 ⟨7, 114038, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38955. -/
noncomputable def v38955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 1 ⟨7, 114038, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38956. -/
noncomputable def v38956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 2 ⟨7, 114038, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38957. -/
noncomputable def v38957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 3 ⟨7, 114038, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38958. -/
noncomputable def v38958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 4 ⟨7, 114038, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38959. -/
noncomputable def v38959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 5 ⟨7, 114038, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38960. -/
noncomputable def v38960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 6 ⟨7, 114038, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38961. -/
noncomputable def v38961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 7 ⟨7, 114038, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38962. -/
noncomputable def v38962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 8 ⟨7, 114038, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38963. -/
noncomputable def v38963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 9 ⟨7, 114038, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38964. -/
noncomputable def v38964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 10 ⟨7, 114038, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38965. -/
noncomputable def v38965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 11 ⟨7, 114038, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38966. -/
noncomputable def v38966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 12 ⟨7, 114038, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38967. -/
noncomputable def v38967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 13 ⟨7, 114038, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38968. -/
noncomputable def v38968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 14 ⟨7, 114038, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38969. -/
noncomputable def v38969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 15 ⟨7, 114038, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38970. -/
noncomputable def v38970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 16 ⟨7, 114038, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38971. -/
noncomputable def v38971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 17 ⟨7, 114038, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38972. -/
noncomputable def v38972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 18 ⟨7, 114038, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38973. -/
noncomputable def v38973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 19 ⟨7, 114038, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38974. -/
noncomputable def v38974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 20 ⟨7, 114038, 2, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38975. -/
noncomputable def v38975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 21 ⟨7, 114038, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38976. -/
noncomputable def v38976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 22 ⟨7, 114038, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38977. -/
noncomputable def v38977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 23 ⟨7, 114038, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38978. -/
noncomputable def v38978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 24 ⟨7, 114038, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38979. -/
noncomputable def v38979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 25 ⟨7, 114038, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38980. -/
noncomputable def v38980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 26 ⟨7, 114038, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38981. -/
noncomputable def v38981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 27 ⟨7, 114038, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38982. -/
noncomputable def v38982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 28 ⟨7, 114038, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38983. -/
noncomputable def v38983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 29 ⟨7, 114038, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38984. -/
noncomputable def v38984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 30 ⟨7, 114038, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38985. -/
noncomputable def v38985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 31 ⟨7, 114038, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38986. -/
noncomputable def v38986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 32 ⟨7, 114038, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38987. -/
noncomputable def v38987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 33 ⟨7, 114038, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38988. -/
noncomputable def v38988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 34 ⟨7, 114038, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38989. -/
noncomputable def v38989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 35 ⟨7, 114038, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38990. -/
noncomputable def v38990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 36 ⟨7, 114038, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38991. -/
noncomputable def v38991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 37 ⟨7, 114038, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38992. -/
noncomputable def v38992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 38 ⟨7, 114038, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38993. -/
noncomputable def v38993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 39 ⟨7, 114038, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38994. -/
noncomputable def v38994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 40 ⟨7, 114038, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38995. -/
noncomputable def v38995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 41 ⟨7, 114038, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38996. -/
noncomputable def v38996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 42 ⟨7, 114038, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38997. -/
noncomputable def v38997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 43 ⟨7, 114038, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38998. -/
noncomputable def v38998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 44 ⟨7, 114038, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 38999. -/
noncomputable def v38999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 45 ⟨7, 114038, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39000. -/
noncomputable def v39000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 46 ⟨7, 114038, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39001. -/
noncomputable def v39001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 47 ⟨7, 114038, 6, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39002. -/
noncomputable def v39002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 48 ⟨7, 114038, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39003. -/
noncomputable def v39003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 49 ⟨7, 114038, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39004. -/
noncomputable def v39004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 50 ⟨7, 114038, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39005. -/
noncomputable def v39005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 51 ⟨7, 114038, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39006. -/
noncomputable def v39006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 52 ⟨7, 114038, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39007. -/
noncomputable def v39007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 53 ⟨7, 114038, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39008. -/
noncomputable def v39008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 54 ⟨7, 114038, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39009. -/
noncomputable def v39009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 55 ⟨7, 114038, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39010. -/
noncomputable def v39010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 56 ⟨7, 114038, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39011. -/
noncomputable def v39011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 57 ⟨7, 114038, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39012. -/
noncomputable def v39012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 58 ⟨7, 114038, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39013. -/
noncomputable def v39013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 59 ⟨7, 114038, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39014. -/
noncomputable def v39014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 60 ⟨7, 114038, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39015. -/
noncomputable def v39015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 61 ⟨7, 114038, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39016. -/
noncomputable def v39016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 62 ⟨7, 114038, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39017. -/
noncomputable def v39017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 63 ⟨7, 114038, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39018. -/
noncomputable def v39018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 64 ⟨7, 114038, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39019. -/
noncomputable def v39019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 65 ⟨7, 114038, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39020. -/
noncomputable def v39020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 66 ⟨7, 114038, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39021. -/
noncomputable def v39021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 67 ⟨7, 114038, 11, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39022. -/
noncomputable def v39022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 68 ⟨7, 114038, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39023. -/
noncomputable def v39023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 69 ⟨7, 114038, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39024. -/
noncomputable def v39024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 70 ⟨7, 114038, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39025. -/
noncomputable def v39025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 71 ⟨7, 114038, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39026. -/
noncomputable def v39026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 72 ⟨7, 114038, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39027. -/
noncomputable def v39027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 73 ⟨7, 114038, 13, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39028. -/
noncomputable def v39028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 74 ⟨7, 114038, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39029. -/
noncomputable def v39029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 75 ⟨7, 114038, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39030. -/
noncomputable def v39030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 76 ⟨7, 114038, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 39031. -/
noncomputable def v39031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114038 group7_114038_valid 77 ⟨7, 114038, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
end EN.Certificate.SharedKeys
