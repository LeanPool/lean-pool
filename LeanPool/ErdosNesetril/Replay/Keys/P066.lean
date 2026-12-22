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
/-- The canonical keys on 7 active vertices and adjacency mask 114490. -/
noncomputable def group7Mask114490 : List PatternKey := [⟨7, 114490, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114490, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114490, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114490, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114490, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114490, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114490, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114490, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114490, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114490, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114490, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114490, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114490, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114490, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114490, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114490, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114490, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114490, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114490, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114490, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114490, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114490, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114490, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114490, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114490_valid : ∀ k ∈ group7Mask114490, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114490 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 40365. -/
noncomputable def v40365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 0 ⟨7, 114490, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40366. -/
noncomputable def v40366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 1 ⟨7, 114490, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40367. -/
noncomputable def v40367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 2 ⟨7, 114490, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40368. -/
noncomputable def v40368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 3 ⟨7, 114490, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40369. -/
noncomputable def v40369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 4 ⟨7, 114490, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40370. -/
noncomputable def v40370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 5 ⟨7, 114490, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40371. -/
noncomputable def v40371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 6 ⟨7, 114490, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40372. -/
noncomputable def v40372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 7 ⟨7, 114490, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40373. -/
noncomputable def v40373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 8 ⟨7, 114490, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40374. -/
noncomputable def v40374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 9 ⟨7, 114490, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40375. -/
noncomputable def v40375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 10 ⟨7, 114490, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40376. -/
noncomputable def v40376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 11 ⟨7, 114490, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40377. -/
noncomputable def v40377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 12 ⟨7, 114490, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40378. -/
noncomputable def v40378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 13 ⟨7, 114490, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40379. -/
noncomputable def v40379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 14 ⟨7, 114490, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40380. -/
noncomputable def v40380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 15 ⟨7, 114490, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40381. -/
noncomputable def v40381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 16 ⟨7, 114490, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40382. -/
noncomputable def v40382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 17 ⟨7, 114490, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40383. -/
noncomputable def v40383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 18 ⟨7, 114490, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40384. -/
noncomputable def v40384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 19 ⟨7, 114490, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40385. -/
noncomputable def v40385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 20 ⟨7, 114490, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40386. -/
noncomputable def v40386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 21 ⟨7, 114490, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40387. -/
noncomputable def v40387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 22 ⟨7, 114490, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40388. -/
noncomputable def v40388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 23 ⟨7, 114490, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40389. -/
noncomputable def v40389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 24 ⟨7, 114490, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40390. -/
noncomputable def v40390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 25 ⟨7, 114490, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40391. -/
noncomputable def v40391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 26 ⟨7, 114490, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40392. -/
noncomputable def v40392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 27 ⟨7, 114490, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40393. -/
noncomputable def v40393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 28 ⟨7, 114490, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40394. -/
noncomputable def v40394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 29 ⟨7, 114490, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40395. -/
noncomputable def v40395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 30 ⟨7, 114490, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40396. -/
noncomputable def v40396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 31 ⟨7, 114490, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40397. -/
noncomputable def v40397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 32 ⟨7, 114490, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40398. -/
noncomputable def v40398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 33 ⟨7, 114490, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40399. -/
noncomputable def v40399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 34 ⟨7, 114490, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40400. -/
noncomputable def v40400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 35 ⟨7, 114490, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40401. -/
noncomputable def v40401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 36 ⟨7, 114490, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40402. -/
noncomputable def v40402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 37 ⟨7, 114490, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40403. -/
noncomputable def v40403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 38 ⟨7, 114490, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40404. -/
noncomputable def v40404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 39 ⟨7, 114490, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40405. -/
noncomputable def v40405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 40 ⟨7, 114490, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40406. -/
noncomputable def v40406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 41 ⟨7, 114490, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40407. -/
noncomputable def v40407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 42 ⟨7, 114490, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40408. -/
noncomputable def v40408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 43 ⟨7, 114490, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40409. -/
noncomputable def v40409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 44 ⟨7, 114490, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40410. -/
noncomputable def v40410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114490 group7_114490_valid 45 ⟨7, 114490, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114491. -/
noncomputable def group7Mask114491 : List PatternKey := [⟨7, 114491, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114491, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114491, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114491, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114491, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114491, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114491, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114491, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114491, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114491, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114491, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114491, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114491, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114491, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114491, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114491, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114491, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114491, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114491, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114491, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114491, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114491, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114491, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114491, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114491, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114491, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114491, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114491, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114491_valid : ∀ k ∈ group7Mask114491, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114491 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 40411. -/
noncomputable def v40411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 0 ⟨7, 114491, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40412. -/
noncomputable def v40412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 1 ⟨7, 114491, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40413. -/
noncomputable def v40413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 2 ⟨7, 114491, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40414. -/
noncomputable def v40414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 3 ⟨7, 114491, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40415. -/
noncomputable def v40415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 4 ⟨7, 114491, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40416. -/
noncomputable def v40416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 5 ⟨7, 114491, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40417. -/
noncomputable def v40417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 6 ⟨7, 114491, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40418. -/
noncomputable def v40418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 7 ⟨7, 114491, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40419. -/
noncomputable def v40419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 8 ⟨7, 114491, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40420. -/
noncomputable def v40420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 9 ⟨7, 114491, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40421. -/
noncomputable def v40421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 10 ⟨7, 114491, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40422. -/
noncomputable def v40422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 11 ⟨7, 114491, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40423. -/
noncomputable def v40423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 12 ⟨7, 114491, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40424. -/
noncomputable def v40424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 13 ⟨7, 114491, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40425. -/
noncomputable def v40425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 14 ⟨7, 114491, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40426. -/
noncomputable def v40426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 15 ⟨7, 114491, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40427. -/
noncomputable def v40427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 16 ⟨7, 114491, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40428. -/
noncomputable def v40428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 17 ⟨7, 114491, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40429. -/
noncomputable def v40429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 18 ⟨7, 114491, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40430. -/
noncomputable def v40430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 19 ⟨7, 114491, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40431. -/
noncomputable def v40431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 20 ⟨7, 114491, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40432. -/
noncomputable def v40432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 21 ⟨7, 114491, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40433. -/
noncomputable def v40433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 22 ⟨7, 114491, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40434. -/
noncomputable def v40434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 23 ⟨7, 114491, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40435. -/
noncomputable def v40435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 24 ⟨7, 114491, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40436. -/
noncomputable def v40436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 25 ⟨7, 114491, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40437. -/
noncomputable def v40437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 26 ⟨7, 114491, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40438. -/
noncomputable def v40438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 27 ⟨7, 114491, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40439. -/
noncomputable def v40439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 28 ⟨7, 114491, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40440. -/
noncomputable def v40440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 29 ⟨7, 114491, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40441. -/
noncomputable def v40441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 30 ⟨7, 114491, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40442. -/
noncomputable def v40442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 31 ⟨7, 114491, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40443. -/
noncomputable def v40443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 32 ⟨7, 114491, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40444. -/
noncomputable def v40444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 33 ⟨7, 114491, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40445. -/
noncomputable def v40445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 34 ⟨7, 114491, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40446. -/
noncomputable def v40446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 35 ⟨7, 114491, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40447. -/
noncomputable def v40447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 36 ⟨7, 114491, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40448. -/
noncomputable def v40448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 37 ⟨7, 114491, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40449. -/
noncomputable def v40449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 38 ⟨7, 114491, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40450. -/
noncomputable def v40450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 39 ⟨7, 114491, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40451. -/
noncomputable def v40451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 40 ⟨7, 114491, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40452. -/
noncomputable def v40452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 41 ⟨7, 114491, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40453. -/
noncomputable def v40453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 42 ⟨7, 114491, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40454. -/
noncomputable def v40454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 43 ⟨7, 114491, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40455. -/
noncomputable def v40455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 44 ⟨7, 114491, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40456. -/
noncomputable def v40456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 45 ⟨7, 114491, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40457. -/
noncomputable def v40457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 46 ⟨7, 114491, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40458. -/
noncomputable def v40458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 47 ⟨7, 114491, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40459. -/
noncomputable def v40459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 48 ⟨7, 114491, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40460. -/
noncomputable def v40460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 49 ⟨7, 114491, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40461. -/
noncomputable def v40461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 50 ⟨7, 114491, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40462. -/
noncomputable def v40462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 51 ⟨7, 114491, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40463. -/
noncomputable def v40463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 52 ⟨7, 114491, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40464. -/
noncomputable def v40464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 53 ⟨7, 114491, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40465. -/
noncomputable def v40465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114491 group7_114491_valid 54 ⟨7, 114491, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114494. -/
noncomputable def group7Mask114494 : List PatternKey := [⟨7, 114494, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114494, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114494, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114494, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114494, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114494, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114494, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114494, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114494, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114494, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114494, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114494, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114494, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114494, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114494, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114494, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114494, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114494, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114494, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114494, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114494, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114494, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114494, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114494, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114494, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114494, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114494, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114494, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114494, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114494, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114494, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114494, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114494, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114494, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114494, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114494, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114494, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114494, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114494_valid : ∀ k ∈ group7Mask114494, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114494 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 40466. -/
noncomputable def v40466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 0 ⟨7, 114494, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40467. -/
noncomputable def v40467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 1 ⟨7, 114494, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40468. -/
noncomputable def v40468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 2 ⟨7, 114494, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40469. -/
noncomputable def v40469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 3 ⟨7, 114494, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40470. -/
noncomputable def v40470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 4 ⟨7, 114494, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40471. -/
noncomputable def v40471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 5 ⟨7, 114494, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40472. -/
noncomputable def v40472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 6 ⟨7, 114494, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40473. -/
noncomputable def v40473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 7 ⟨7, 114494, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40474. -/
noncomputable def v40474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 8 ⟨7, 114494, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40475. -/
noncomputable def v40475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 9 ⟨7, 114494, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40476. -/
noncomputable def v40476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 10 ⟨7, 114494, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40477. -/
noncomputable def v40477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 11 ⟨7, 114494, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40478. -/
noncomputable def v40478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 12 ⟨7, 114494, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40479. -/
noncomputable def v40479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 13 ⟨7, 114494, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40480. -/
noncomputable def v40480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 14 ⟨7, 114494, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40481. -/
noncomputable def v40481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 15 ⟨7, 114494, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40482. -/
noncomputable def v40482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 16 ⟨7, 114494, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40483. -/
noncomputable def v40483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 17 ⟨7, 114494, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40484. -/
noncomputable def v40484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 18 ⟨7, 114494, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40485. -/
noncomputable def v40485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 19 ⟨7, 114494, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40486. -/
noncomputable def v40486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 20 ⟨7, 114494, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40487. -/
noncomputable def v40487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 21 ⟨7, 114494, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40488. -/
noncomputable def v40488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 22 ⟨7, 114494, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40489. -/
noncomputable def v40489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 23 ⟨7, 114494, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40490. -/
noncomputable def v40490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 24 ⟨7, 114494, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40491. -/
noncomputable def v40491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 25 ⟨7, 114494, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40492. -/
noncomputable def v40492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 26 ⟨7, 114494, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40493. -/
noncomputable def v40493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 27 ⟨7, 114494, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40494. -/
noncomputable def v40494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 28 ⟨7, 114494, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40495. -/
noncomputable def v40495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 29 ⟨7, 114494, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40496. -/
noncomputable def v40496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 30 ⟨7, 114494, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40497. -/
noncomputable def v40497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 31 ⟨7, 114494, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40498. -/
noncomputable def v40498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 32 ⟨7, 114494, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40499. -/
noncomputable def v40499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 33 ⟨7, 114494, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40500. -/
noncomputable def v40500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 34 ⟨7, 114494, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40501. -/
noncomputable def v40501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 35 ⟨7, 114494, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40502. -/
noncomputable def v40502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 36 ⟨7, 114494, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40503. -/
noncomputable def v40503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114494 group7_114494_valid 37 ⟨7, 114494, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114495. -/
noncomputable def group7Mask114495 : List PatternKey := [⟨7, 114495, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114495, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114495, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114495, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114495, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114495, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114495, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114495, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114495, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114495, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114495, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114495, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114495, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114495, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114495, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114495, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114495, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114495, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114495, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114495, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114495, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114495, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114495, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114495, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114495_valid : ∀ k ∈ group7Mask114495, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114495 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 40504. -/
noncomputable def v40504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 0 ⟨7, 114495, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40505. -/
noncomputable def v40505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 1 ⟨7, 114495, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40506. -/
noncomputable def v40506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 2 ⟨7, 114495, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40507. -/
noncomputable def v40507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 3 ⟨7, 114495, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40508. -/
noncomputable def v40508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 4 ⟨7, 114495, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40509. -/
noncomputable def v40509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 5 ⟨7, 114495, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40510. -/
noncomputable def v40510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 6 ⟨7, 114495, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40511. -/
noncomputable def v40511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 7 ⟨7, 114495, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40512. -/
noncomputable def v40512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 8 ⟨7, 114495, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40513. -/
noncomputable def v40513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 9 ⟨7, 114495, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40514. -/
noncomputable def v40514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 10 ⟨7, 114495, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40515. -/
noncomputable def v40515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 11 ⟨7, 114495, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40516. -/
noncomputable def v40516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 12 ⟨7, 114495, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40517. -/
noncomputable def v40517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 13 ⟨7, 114495, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40518. -/
noncomputable def v40518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 14 ⟨7, 114495, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40519. -/
noncomputable def v40519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 15 ⟨7, 114495, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40520. -/
noncomputable def v40520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 16 ⟨7, 114495, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40521. -/
noncomputable def v40521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 17 ⟨7, 114495, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40522. -/
noncomputable def v40522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 18 ⟨7, 114495, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40523. -/
noncomputable def v40523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 19 ⟨7, 114495, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40524. -/
noncomputable def v40524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 20 ⟨7, 114495, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40525. -/
noncomputable def v40525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 21 ⟨7, 114495, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40526. -/
noncomputable def v40526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 22 ⟨7, 114495, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40527. -/
noncomputable def v40527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 23 ⟨7, 114495, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40528. -/
noncomputable def v40528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 24 ⟨7, 114495, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40529. -/
noncomputable def v40529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 25 ⟨7, 114495, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40530. -/
noncomputable def v40530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 26 ⟨7, 114495, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40531. -/
noncomputable def v40531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 27 ⟨7, 114495, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40532. -/
noncomputable def v40532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 28 ⟨7, 114495, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40533. -/
noncomputable def v40533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 29 ⟨7, 114495, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40534. -/
noncomputable def v40534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 30 ⟨7, 114495, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40535. -/
noncomputable def v40535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 31 ⟨7, 114495, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40536. -/
noncomputable def v40536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 32 ⟨7, 114495, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40537. -/
noncomputable def v40537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 33 ⟨7, 114495, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40538. -/
noncomputable def v40538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 34 ⟨7, 114495, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40539. -/
noncomputable def v40539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 35 ⟨7, 114495, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40540. -/
noncomputable def v40540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 36 ⟨7, 114495, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40541. -/
noncomputable def v40541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 37 ⟨7, 114495, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40542. -/
noncomputable def v40542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 38 ⟨7, 114495, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40543. -/
noncomputable def v40543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 39 ⟨7, 114495, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40544. -/
noncomputable def v40544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 40 ⟨7, 114495, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40545. -/
noncomputable def v40545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 41 ⟨7, 114495, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40546. -/
noncomputable def v40546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 42 ⟨7, 114495, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40547. -/
noncomputable def v40547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 43 ⟨7, 114495, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40548. -/
noncomputable def v40548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 44 ⟨7, 114495, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40549. -/
noncomputable def v40549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114495 group7_114495_valid 45 ⟨7, 114495, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114554. -/
noncomputable def group7Mask114554 : List PatternKey := [⟨7, 114554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114554, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114554, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114554, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114554, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114554, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114554, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114554, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114554, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114554, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114554, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114554, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114554, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114554, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114554, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114554, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114554, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114554_valid : ∀ k ∈ group7Mask114554, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114554 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 40550. -/
noncomputable def v40550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 0 ⟨7, 114554, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40551. -/
noncomputable def v40551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 1 ⟨7, 114554, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40552. -/
noncomputable def v40552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 2 ⟨7, 114554, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40553. -/
noncomputable def v40553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 3 ⟨7, 114554, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40554. -/
noncomputable def v40554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 4 ⟨7, 114554, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40555. -/
noncomputable def v40555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 5 ⟨7, 114554, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40556. -/
noncomputable def v40556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 6 ⟨7, 114554, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40557. -/
noncomputable def v40557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 7 ⟨7, 114554, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40558. -/
noncomputable def v40558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 8 ⟨7, 114554, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40559. -/
noncomputable def v40559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 9 ⟨7, 114554, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40560. -/
noncomputable def v40560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 10 ⟨7, 114554, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40561. -/
noncomputable def v40561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 11 ⟨7, 114554, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40562. -/
noncomputable def v40562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 12 ⟨7, 114554, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40563. -/
noncomputable def v40563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 13 ⟨7, 114554, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40564. -/
noncomputable def v40564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 14 ⟨7, 114554, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40565. -/
noncomputable def v40565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 15 ⟨7, 114554, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40566. -/
noncomputable def v40566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 16 ⟨7, 114554, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40567. -/
noncomputable def v40567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 17 ⟨7, 114554, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40568. -/
noncomputable def v40568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 18 ⟨7, 114554, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40569. -/
noncomputable def v40569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 19 ⟨7, 114554, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40570. -/
noncomputable def v40570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 20 ⟨7, 114554, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40571. -/
noncomputable def v40571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 21 ⟨7, 114554, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40572. -/
noncomputable def v40572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 22 ⟨7, 114554, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40573. -/
noncomputable def v40573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 23 ⟨7, 114554, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40574. -/
noncomputable def v40574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 24 ⟨7, 114554, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40575. -/
noncomputable def v40575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 25 ⟨7, 114554, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40576. -/
noncomputable def v40576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 26 ⟨7, 114554, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40577. -/
noncomputable def v40577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 27 ⟨7, 114554, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40578. -/
noncomputable def v40578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 28 ⟨7, 114554, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40579. -/
noncomputable def v40579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 29 ⟨7, 114554, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40580. -/
noncomputable def v40580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 30 ⟨7, 114554, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40581. -/
noncomputable def v40581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 31 ⟨7, 114554, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40582. -/
noncomputable def v40582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 32 ⟨7, 114554, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40583. -/
noncomputable def v40583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114554 group7_114554_valid 33 ⟨7, 114554, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114555. -/
noncomputable def group7Mask114555 : List PatternKey := [⟨7, 114555, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114555, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114555, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114555, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114555, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114555, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114555, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114555, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114555, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114555, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114555, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114555, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114555, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114555, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114555, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114555, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114555, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114555, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114555, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114555, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114555, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114555_valid : ∀ k ∈ group7Mask114555, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114555 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 40584. -/
noncomputable def v40584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 0 ⟨7, 114555, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40585. -/
noncomputable def v40585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 1 ⟨7, 114555, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40586. -/
noncomputable def v40586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 2 ⟨7, 114555, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40587. -/
noncomputable def v40587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 3 ⟨7, 114555, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40588. -/
noncomputable def v40588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 4 ⟨7, 114555, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40589. -/
noncomputable def v40589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 5 ⟨7, 114555, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40590. -/
noncomputable def v40590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 6 ⟨7, 114555, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40591. -/
noncomputable def v40591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 7 ⟨7, 114555, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40592. -/
noncomputable def v40592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 8 ⟨7, 114555, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40593. -/
noncomputable def v40593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 9 ⟨7, 114555, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40594. -/
noncomputable def v40594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 10 ⟨7, 114555, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40595. -/
noncomputable def v40595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 11 ⟨7, 114555, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40596. -/
noncomputable def v40596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 12 ⟨7, 114555, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40597. -/
noncomputable def v40597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 13 ⟨7, 114555, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40598. -/
noncomputable def v40598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 14 ⟨7, 114555, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40599. -/
noncomputable def v40599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 15 ⟨7, 114555, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40600. -/
noncomputable def v40600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 16 ⟨7, 114555, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40601. -/
noncomputable def v40601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 17 ⟨7, 114555, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40602. -/
noncomputable def v40602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 18 ⟨7, 114555, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40603. -/
noncomputable def v40603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 19 ⟨7, 114555, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40604. -/
noncomputable def v40604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 20 ⟨7, 114555, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40605. -/
noncomputable def v40605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 21 ⟨7, 114555, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40606. -/
noncomputable def v40606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 22 ⟨7, 114555, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40607. -/
noncomputable def v40607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 23 ⟨7, 114555, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40608. -/
noncomputable def v40608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 24 ⟨7, 114555, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40609. -/
noncomputable def v40609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 25 ⟨7, 114555, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40610. -/
noncomputable def v40610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 26 ⟨7, 114555, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40611. -/
noncomputable def v40611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 27 ⟨7, 114555, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40612. -/
noncomputable def v40612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 28 ⟨7, 114555, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40613. -/
noncomputable def v40613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 29 ⟨7, 114555, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40614. -/
noncomputable def v40614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 30 ⟨7, 114555, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40615. -/
noncomputable def v40615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 31 ⟨7, 114555, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40616. -/
noncomputable def v40616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 32 ⟨7, 114555, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40617. -/
noncomputable def v40617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 33 ⟨7, 114555, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40618. -/
noncomputable def v40618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 34 ⟨7, 114555, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40619. -/
noncomputable def v40619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 35 ⟨7, 114555, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40620. -/
noncomputable def v40620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 36 ⟨7, 114555, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40621. -/
noncomputable def v40621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 37 ⟨7, 114555, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40622. -/
noncomputable def v40622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 38 ⟨7, 114555, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40623. -/
noncomputable def v40623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 39 ⟨7, 114555, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40624. -/
noncomputable def v40624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114555 group7_114555_valid 40 ⟨7, 114555, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114556. -/
noncomputable def group7Mask114556 : List PatternKey := [⟨7, 114556, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114556, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114556, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114556, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114556, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114556, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114556, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114556, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114556, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114556, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114556, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114556, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114556, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114556, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114556, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114556, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114556, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114556, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114556, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114556, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114556, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114556, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114556, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114556, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114556, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114556, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114556, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114556, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114556, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114556, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114556, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114556_valid : ∀ k ∈ group7Mask114556, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114556 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 40625. -/
noncomputable def v40625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114556 group7_114556_valid 0 ⟨7, 114556, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40626. -/
noncomputable def v40626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114556 group7_114556_valid 1 ⟨7, 114556, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40627. -/
noncomputable def v40627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114556 group7_114556_valid 2 ⟨7, 114556, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40628. -/
noncomputable def v40628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114556 group7_114556_valid 3 ⟨7, 114556, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40629. -/
noncomputable def v40629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114556 group7_114556_valid 4 ⟨7, 114556, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40630. -/
noncomputable def v40630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114556 group7_114556_valid 5 ⟨7, 114556, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40631. -/
noncomputable def v40631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114556 group7_114556_valid 6 ⟨7, 114556, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40632. -/
noncomputable def v40632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114556 group7_114556_valid 7 ⟨7, 114556, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40633. -/
noncomputable def v40633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114556 group7_114556_valid 8 ⟨7, 114556, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40634. -/
noncomputable def v40634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114556 group7_114556_valid 9 ⟨7, 114556, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40635. -/
noncomputable def v40635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114556 group7_114556_valid 10 ⟨7, 114556, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40636. -/
noncomputable def v40636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114556 group7_114556_valid 11 ⟨7, 114556, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40637. -/
noncomputable def v40637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114556 group7_114556_valid 12 ⟨7, 114556, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40638. -/
noncomputable def v40638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114556 group7_114556_valid 13 ⟨7, 114556, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40639. -/
noncomputable def v40639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114556 group7_114556_valid 14 ⟨7, 114556, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40640. -/
noncomputable def v40640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114556 group7_114556_valid 15 ⟨7, 114556, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40641. -/
noncomputable def v40641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114556 group7_114556_valid 16 ⟨7, 114556, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40642. -/
noncomputable def v40642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114556 group7_114556_valid 17 ⟨7, 114556, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40643. -/
noncomputable def v40643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114556 group7_114556_valid 18 ⟨7, 114556, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40644. -/
noncomputable def v40644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114556 group7_114556_valid 19 ⟨7, 114556, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40645. -/
noncomputable def v40645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114556 group7_114556_valid 20 ⟨7, 114556, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40646. -/
noncomputable def v40646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114556 group7_114556_valid 21 ⟨7, 114556, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40647. -/
noncomputable def v40647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114556 group7_114556_valid 22 ⟨7, 114556, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40648. -/
noncomputable def v40648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114556 group7_114556_valid 23 ⟨7, 114556, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40649. -/
noncomputable def v40649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114556 group7_114556_valid 24 ⟨7, 114556, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40650. -/
noncomputable def v40650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114556 group7_114556_valid 25 ⟨7, 114556, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40651. -/
noncomputable def v40651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114556 group7_114556_valid 26 ⟨7, 114556, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40652. -/
noncomputable def v40652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114556 group7_114556_valid 27 ⟨7, 114556, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40653. -/
noncomputable def v40653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114556 group7_114556_valid 28 ⟨7, 114556, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40654. -/
noncomputable def v40654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114556 group7_114556_valid 29 ⟨7, 114556, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40655. -/
noncomputable def v40655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114556 group7_114556_valid 30 ⟨7, 114556, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114557. -/
noncomputable def group7Mask114557 : List PatternKey := [⟨7, 114557, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114557, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114557, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114557, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114557, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114557, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114557, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114557, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114557, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114557, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114557, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114557, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114557, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114557, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114557, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114557, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114557, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114557, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114557, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114557_valid : ∀ k ∈ group7Mask114557, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114557 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 40656. -/
noncomputable def v40656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 0 ⟨7, 114557, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40657. -/
noncomputable def v40657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 1 ⟨7, 114557, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40658. -/
noncomputable def v40658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 2 ⟨7, 114557, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40659. -/
noncomputable def v40659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 3 ⟨7, 114557, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40660. -/
noncomputable def v40660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 4 ⟨7, 114557, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40661. -/
noncomputable def v40661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 5 ⟨7, 114557, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40662. -/
noncomputable def v40662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 6 ⟨7, 114557, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40663. -/
noncomputable def v40663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 7 ⟨7, 114557, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40664. -/
noncomputable def v40664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 8 ⟨7, 114557, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40665. -/
noncomputable def v40665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 9 ⟨7, 114557, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40666. -/
noncomputable def v40666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 10 ⟨7, 114557, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40667. -/
noncomputable def v40667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 11 ⟨7, 114557, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40668. -/
noncomputable def v40668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 12 ⟨7, 114557, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40669. -/
noncomputable def v40669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 13 ⟨7, 114557, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40670. -/
noncomputable def v40670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 14 ⟨7, 114557, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40671. -/
noncomputable def v40671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 15 ⟨7, 114557, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40672. -/
noncomputable def v40672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 16 ⟨7, 114557, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40673. -/
noncomputable def v40673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 17 ⟨7, 114557, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40674. -/
noncomputable def v40674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 18 ⟨7, 114557, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40675. -/
noncomputable def v40675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 19 ⟨7, 114557, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40676. -/
noncomputable def v40676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 20 ⟨7, 114557, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40677. -/
noncomputable def v40677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 21 ⟨7, 114557, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40678. -/
noncomputable def v40678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 22 ⟨7, 114557, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40679. -/
noncomputable def v40679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 23 ⟨7, 114557, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40680. -/
noncomputable def v40680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 24 ⟨7, 114557, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40681. -/
noncomputable def v40681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 25 ⟨7, 114557, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40682. -/
noncomputable def v40682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 26 ⟨7, 114557, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40683. -/
noncomputable def v40683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 27 ⟨7, 114557, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40684. -/
noncomputable def v40684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 28 ⟨7, 114557, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40685. -/
noncomputable def v40685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 29 ⟨7, 114557, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40686. -/
noncomputable def v40686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 30 ⟨7, 114557, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40687. -/
noncomputable def v40687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 31 ⟨7, 114557, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40688. -/
noncomputable def v40688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 32 ⟨7, 114557, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40689. -/
noncomputable def v40689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 33 ⟨7, 114557, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40690. -/
noncomputable def v40690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 34 ⟨7, 114557, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40691. -/
noncomputable def v40691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 35 ⟨7, 114557, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40692. -/
noncomputable def v40692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114557 group7_114557_valid 36 ⟨7, 114557, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114558. -/
noncomputable def group7Mask114558 : List PatternKey := [⟨7, 114558, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114558, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114558, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114558, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114558, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114558, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114558, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114558, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114558, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114558, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114558, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114558, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114558, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114558, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114558, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114558, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114558, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114558, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114558, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114558, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114558, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114558, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114558, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114558, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114558, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114558, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114558, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114558, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114558, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114558, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114558, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114558, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114558, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114558_valid : ∀ k ∈ group7Mask114558, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114558 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 40693. -/
noncomputable def v40693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 0 ⟨7, 114558, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40694. -/
noncomputable def v40694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 1 ⟨7, 114558, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40695. -/
noncomputable def v40695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 2 ⟨7, 114558, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40696. -/
noncomputable def v40696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 3 ⟨7, 114558, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40697. -/
noncomputable def v40697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 4 ⟨7, 114558, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40698. -/
noncomputable def v40698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 5 ⟨7, 114558, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40699. -/
noncomputable def v40699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 6 ⟨7, 114558, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40700. -/
noncomputable def v40700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 7 ⟨7, 114558, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40701. -/
noncomputable def v40701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 8 ⟨7, 114558, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40702. -/
noncomputable def v40702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 9 ⟨7, 114558, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40703. -/
noncomputable def v40703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 10 ⟨7, 114558, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40704. -/
noncomputable def v40704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 11 ⟨7, 114558, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40705. -/
noncomputable def v40705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 12 ⟨7, 114558, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40706. -/
noncomputable def v40706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 13 ⟨7, 114558, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40707. -/
noncomputable def v40707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 14 ⟨7, 114558, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40708. -/
noncomputable def v40708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 15 ⟨7, 114558, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40709. -/
noncomputable def v40709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 16 ⟨7, 114558, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40710. -/
noncomputable def v40710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 17 ⟨7, 114558, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40711. -/
noncomputable def v40711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 18 ⟨7, 114558, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40712. -/
noncomputable def v40712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 19 ⟨7, 114558, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40713. -/
noncomputable def v40713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 20 ⟨7, 114558, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40714. -/
noncomputable def v40714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 21 ⟨7, 114558, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40715. -/
noncomputable def v40715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 22 ⟨7, 114558, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40716. -/
noncomputable def v40716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 23 ⟨7, 114558, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40717. -/
noncomputable def v40717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 24 ⟨7, 114558, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40718. -/
noncomputable def v40718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 25 ⟨7, 114558, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40719. -/
noncomputable def v40719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 26 ⟨7, 114558, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40720. -/
noncomputable def v40720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 27 ⟨7, 114558, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40721. -/
noncomputable def v40721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 28 ⟨7, 114558, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40722. -/
noncomputable def v40722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 29 ⟨7, 114558, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40723. -/
noncomputable def v40723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 30 ⟨7, 114558, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40724. -/
noncomputable def v40724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 31 ⟨7, 114558, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40725. -/
noncomputable def v40725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 32 ⟨7, 114558, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40726. -/
noncomputable def v40726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 33 ⟨7, 114558, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40727. -/
noncomputable def v40727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 34 ⟨7, 114558, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40728. -/
noncomputable def v40728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 35 ⟨7, 114558, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40729. -/
noncomputable def v40729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 36 ⟨7, 114558, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40730. -/
noncomputable def v40730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 37 ⟨7, 114558, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40731. -/
noncomputable def v40731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 38 ⟨7, 114558, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40732. -/
noncomputable def v40732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 39 ⟨7, 114558, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40733. -/
noncomputable def v40733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 40 ⟨7, 114558, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40734. -/
noncomputable def v40734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 41 ⟨7, 114558, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40735. -/
noncomputable def v40735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 42 ⟨7, 114558, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40736. -/
noncomputable def v40736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 43 ⟨7, 114558, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40737. -/
noncomputable def v40737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 44 ⟨7, 114558, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40738. -/
noncomputable def v40738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 45 ⟨7, 114558, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40739. -/
noncomputable def v40739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 46 ⟨7, 114558, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40740. -/
noncomputable def v40740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 47 ⟨7, 114558, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40741. -/
noncomputable def v40741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 48 ⟨7, 114558, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40742. -/
noncomputable def v40742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 49 ⟨7, 114558, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40743. -/
noncomputable def v40743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 50 ⟨7, 114558, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40744. -/
noncomputable def v40744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 51 ⟨7, 114558, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40745. -/
noncomputable def v40745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 52 ⟨7, 114558, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40746. -/
noncomputable def v40746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 53 ⟨7, 114558, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40747. -/
noncomputable def v40747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 54 ⟨7, 114558, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40748. -/
noncomputable def v40748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 55 ⟨7, 114558, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40749. -/
noncomputable def v40749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 56 ⟨7, 114558, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40750. -/
noncomputable def v40750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 57 ⟨7, 114558, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40751. -/
noncomputable def v40751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 58 ⟨7, 114558, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40752. -/
noncomputable def v40752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 59 ⟨7, 114558, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40753. -/
noncomputable def v40753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 60 ⟨7, 114558, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40754. -/
noncomputable def v40754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 61 ⟨7, 114558, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40755. -/
noncomputable def v40755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 62 ⟨7, 114558, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40756. -/
noncomputable def v40756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 63 ⟨7, 114558, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40757. -/
noncomputable def v40757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114558 group7_114558_valid 64 ⟨7, 114558, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114559. -/
noncomputable def group7Mask114559 : List PatternKey := [⟨7, 114559, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114559, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114559, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114559_valid : ∀ k ∈ group7Mask114559, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114559 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 40758. -/
noncomputable def v40758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 0 ⟨7, 114559, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40759. -/
noncomputable def v40759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 1 ⟨7, 114559, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40760. -/
noncomputable def v40760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 2 ⟨7, 114559, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40761. -/
noncomputable def v40761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 3 ⟨7, 114559, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40762. -/
noncomputable def v40762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 4 ⟨7, 114559, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40763. -/
noncomputable def v40763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 5 ⟨7, 114559, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40764. -/
noncomputable def v40764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 6 ⟨7, 114559, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40765. -/
noncomputable def v40765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 7 ⟨7, 114559, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40766. -/
noncomputable def v40766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 8 ⟨7, 114559, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40767. -/
noncomputable def v40767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 9 ⟨7, 114559, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40768. -/
noncomputable def v40768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 10 ⟨7, 114559, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40769. -/
noncomputable def v40769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 11 ⟨7, 114559, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40770. -/
noncomputable def v40770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 12 ⟨7, 114559, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40771. -/
noncomputable def v40771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 13 ⟨7, 114559, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40772. -/
noncomputable def v40772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 14 ⟨7, 114559, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40773. -/
noncomputable def v40773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 15 ⟨7, 114559, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40774. -/
noncomputable def v40774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 16 ⟨7, 114559, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40775. -/
noncomputable def v40775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 17 ⟨7, 114559, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40776. -/
noncomputable def v40776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 18 ⟨7, 114559, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40777. -/
noncomputable def v40777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 19 ⟨7, 114559, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40778. -/
noncomputable def v40778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 20 ⟨7, 114559, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40779. -/
noncomputable def v40779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 21 ⟨7, 114559, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40780. -/
noncomputable def v40780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 22 ⟨7, 114559, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40781. -/
noncomputable def v40781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 23 ⟨7, 114559, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40782. -/
noncomputable def v40782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 24 ⟨7, 114559, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40783. -/
noncomputable def v40783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 25 ⟨7, 114559, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40784. -/
noncomputable def v40784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 26 ⟨7, 114559, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40785. -/
noncomputable def v40785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 27 ⟨7, 114559, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40786. -/
noncomputable def v40786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 28 ⟨7, 114559, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40787. -/
noncomputable def v40787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 29 ⟨7, 114559, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40788. -/
noncomputable def v40788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 30 ⟨7, 114559, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40789. -/
noncomputable def v40789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 31 ⟨7, 114559, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40790. -/
noncomputable def v40790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 32 ⟨7, 114559, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40791. -/
noncomputable def v40791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 33 ⟨7, 114559, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40792. -/
noncomputable def v40792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 34 ⟨7, 114559, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40793. -/
noncomputable def v40793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 35 ⟨7, 114559, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40794. -/
noncomputable def v40794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 36 ⟨7, 114559, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40795. -/
noncomputable def v40795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 37 ⟨7, 114559, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40796. -/
noncomputable def v40796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 38 ⟨7, 114559, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40797. -/
noncomputable def v40797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 39 ⟨7, 114559, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40798. -/
noncomputable def v40798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 40 ⟨7, 114559, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40799. -/
noncomputable def v40799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 41 ⟨7, 114559, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40800. -/
noncomputable def v40800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 42 ⟨7, 114559, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40801. -/
noncomputable def v40801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 43 ⟨7, 114559, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40802. -/
noncomputable def v40802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 44 ⟨7, 114559, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40803. -/
noncomputable def v40803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 45 ⟨7, 114559, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40804. -/
noncomputable def v40804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 46 ⟨7, 114559, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40805. -/
noncomputable def v40805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 47 ⟨7, 114559, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40806. -/
noncomputable def v40806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 48 ⟨7, 114559, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40807. -/
noncomputable def v40807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 49 ⟨7, 114559, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40808. -/
noncomputable def v40808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 50 ⟨7, 114559, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40809. -/
noncomputable def v40809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 51 ⟨7, 114559, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40810. -/
noncomputable def v40810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 52 ⟨7, 114559, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40811. -/
noncomputable def v40811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 53 ⟨7, 114559, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40812. -/
noncomputable def v40812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 54 ⟨7, 114559, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40813. -/
noncomputable def v40813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 55 ⟨7, 114559, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40814. -/
noncomputable def v40814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 56 ⟨7, 114559, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40815. -/
noncomputable def v40815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 57 ⟨7, 114559, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40816. -/
noncomputable def v40816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 58 ⟨7, 114559, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40817. -/
noncomputable def v40817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 59 ⟨7, 114559, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40818. -/
noncomputable def v40818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 60 ⟨7, 114559, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40819. -/
noncomputable def v40819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 61 ⟨7, 114559, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40820. -/
noncomputable def v40820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 62 ⟨7, 114559, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40821. -/
noncomputable def v40821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 63 ⟨7, 114559, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40822. -/
noncomputable def v40822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 64 ⟨7, 114559, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40823. -/
noncomputable def v40823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 65 ⟨7, 114559, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40824. -/
noncomputable def v40824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 66 ⟨7, 114559, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40825. -/
noncomputable def v40825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 67 ⟨7, 114559, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40826. -/
noncomputable def v40826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 68 ⟨7, 114559, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40827. -/
noncomputable def v40827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 69 ⟨7, 114559, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40828. -/
noncomputable def v40828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 70 ⟨7, 114559, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40829. -/
noncomputable def v40829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 71 ⟨7, 114559, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40830. -/
noncomputable def v40830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 72 ⟨7, 114559, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40831. -/
noncomputable def v40831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 73 ⟨7, 114559, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40832. -/
noncomputable def v40832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 74 ⟨7, 114559, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40833. -/
noncomputable def v40833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114559 group7_114559_valid 75 ⟨7, 114559, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114686. -/
noncomputable def group7Mask114686 : List PatternKey := [⟨7, 114686, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114686, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114686, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114686, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114686, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114686, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114686, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114686, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114686, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114686, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114686, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114686, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114686, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114686, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114686, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114686, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114686_valid : ∀ k ∈ group7Mask114686, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114686 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 40834. -/
noncomputable def v40834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114686 group7_114686_valid 0 ⟨7, 114686, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40835. -/
noncomputable def v40835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114686 group7_114686_valid 1 ⟨7, 114686, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40836. -/
noncomputable def v40836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114686 group7_114686_valid 2 ⟨7, 114686, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40837. -/
noncomputable def v40837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114686 group7_114686_valid 3 ⟨7, 114686, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40838. -/
noncomputable def v40838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114686 group7_114686_valid 4 ⟨7, 114686, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40839. -/
noncomputable def v40839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114686 group7_114686_valid 5 ⟨7, 114686, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40840. -/
noncomputable def v40840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114686 group7_114686_valid 6 ⟨7, 114686, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40841. -/
noncomputable def v40841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114686 group7_114686_valid 7 ⟨7, 114686, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40842. -/
noncomputable def v40842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114686 group7_114686_valid 8 ⟨7, 114686, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40843. -/
noncomputable def v40843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114686 group7_114686_valid 9 ⟨7, 114686, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40844. -/
noncomputable def v40844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114686 group7_114686_valid 10 ⟨7, 114686, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40845. -/
noncomputable def v40845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114686 group7_114686_valid 11 ⟨7, 114686, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40846. -/
noncomputable def v40846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114686 group7_114686_valid 12 ⟨7, 114686, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40847. -/
noncomputable def v40847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114686 group7_114686_valid 13 ⟨7, 114686, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40848. -/
noncomputable def v40848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114686 group7_114686_valid 14 ⟨7, 114686, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40849. -/
noncomputable def v40849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114686 group7_114686_valid 15 ⟨7, 114686, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40850. -/
noncomputable def v40850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114686 group7_114686_valid 16 ⟨7, 114686, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40851. -/
noncomputable def v40851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114686 group7_114686_valid 17 ⟨7, 114686, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40852. -/
noncomputable def v40852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114686 group7_114686_valid 18 ⟨7, 114686, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40853. -/
noncomputable def v40853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114686 group7_114686_valid 19 ⟨7, 114686, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40854. -/
noncomputable def v40854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114686 group7_114686_valid 20 ⟨7, 114686, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40855. -/
noncomputable def v40855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114686 group7_114686_valid 21 ⟨7, 114686, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40856. -/
noncomputable def v40856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114686 group7_114686_valid 22 ⟨7, 114686, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40857. -/
noncomputable def v40857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114686 group7_114686_valid 23 ⟨7, 114686, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40858. -/
noncomputable def v40858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114686 group7_114686_valid 24 ⟨7, 114686, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40859. -/
noncomputable def v40859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114686 group7_114686_valid 25 ⟨7, 114686, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40860. -/
noncomputable def v40860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114686 group7_114686_valid 26 ⟨7, 114686, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40861. -/
noncomputable def v40861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114686 group7_114686_valid 27 ⟨7, 114686, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40862. -/
noncomputable def v40862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114686 group7_114686_valid 28 ⟨7, 114686, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40863. -/
noncomputable def v40863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114686 group7_114686_valid 29 ⟨7, 114686, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 114687. -/
noncomputable def group7Mask114687 : List PatternKey := [⟨7, 114687, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 114687, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114687, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114687, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114687, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114687, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114687, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114687, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114687, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114687, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114687, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114687, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114687, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114687, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114687, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114687, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114687, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114687, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    114687, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_114687_valid : ∀ k ∈ group7Mask114687, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (114687 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 40864. -/
noncomputable def v40864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 0 ⟨7, 114687, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40865. -/
noncomputable def v40865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 1 ⟨7, 114687, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40866. -/
noncomputable def v40866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 2 ⟨7, 114687, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40867. -/
noncomputable def v40867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 3 ⟨7, 114687, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40868. -/
noncomputable def v40868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 4 ⟨7, 114687, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40869. -/
noncomputable def v40869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 5 ⟨7, 114687, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40870. -/
noncomputable def v40870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 6 ⟨7, 114687, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40871. -/
noncomputable def v40871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 7 ⟨7, 114687, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40872. -/
noncomputable def v40872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 8 ⟨7, 114687, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40873. -/
noncomputable def v40873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 9 ⟨7, 114687, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40874. -/
noncomputable def v40874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 10 ⟨7, 114687, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40875. -/
noncomputable def v40875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 11 ⟨7, 114687, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40876. -/
noncomputable def v40876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 12 ⟨7, 114687, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40877. -/
noncomputable def v40877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 13 ⟨7, 114687, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40878. -/
noncomputable def v40878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 14 ⟨7, 114687, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40879. -/
noncomputable def v40879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 15 ⟨7, 114687, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40880. -/
noncomputable def v40880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 16 ⟨7, 114687, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40881. -/
noncomputable def v40881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 17 ⟨7, 114687, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40882. -/
noncomputable def v40882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 18 ⟨7, 114687, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40883. -/
noncomputable def v40883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 19 ⟨7, 114687, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40884. -/
noncomputable def v40884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 20 ⟨7, 114687, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40885. -/
noncomputable def v40885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 21 ⟨7, 114687, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40886. -/
noncomputable def v40886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 22 ⟨7, 114687, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40887. -/
noncomputable def v40887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 23 ⟨7, 114687, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40888. -/
noncomputable def v40888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 24 ⟨7, 114687, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40889. -/
noncomputable def v40889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 25 ⟨7, 114687, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40890. -/
noncomputable def v40890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 26 ⟨7, 114687, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40891. -/
noncomputable def v40891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 27 ⟨7, 114687, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40892. -/
noncomputable def v40892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 28 ⟨7, 114687, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40893. -/
noncomputable def v40893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 29 ⟨7, 114687, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40894. -/
noncomputable def v40894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 30 ⟨7, 114687, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40895. -/
noncomputable def v40895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 31 ⟨7, 114687, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40896. -/
noncomputable def v40896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 32 ⟨7, 114687, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40897. -/
noncomputable def v40897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 33 ⟨7, 114687, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40898. -/
noncomputable def v40898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 34 ⟨7, 114687, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40899. -/
noncomputable def v40899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask114687 group7_114687_valid 35 ⟨7, 114687, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 120383. -/
noncomputable def group7Mask120383 : List PatternKey := [⟨7, 120383, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 120383, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120383, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120383, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120383, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120383, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120383, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120383, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120383, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120383, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120383, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_120383_valid : ∀ k ∈ group7Mask120383, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (120383 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 40900. -/
noncomputable def v40900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120383 group7_120383_valid 0 ⟨7, 120383, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40901. -/
noncomputable def v40901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120383 group7_120383_valid 1 ⟨7, 120383, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40902. -/
noncomputable def v40902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120383 group7_120383_valid 2 ⟨7, 120383, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40903. -/
noncomputable def v40903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120383 group7_120383_valid 3 ⟨7, 120383, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40904. -/
noncomputable def v40904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120383 group7_120383_valid 4 ⟨7, 120383, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40905. -/
noncomputable def v40905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120383 group7_120383_valid 5 ⟨7, 120383, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40906. -/
noncomputable def v40906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120383 group7_120383_valid 6 ⟨7, 120383, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40907. -/
noncomputable def v40907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120383 group7_120383_valid 7 ⟨7, 120383, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40908. -/
noncomputable def v40908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120383 group7_120383_valid 8 ⟨7, 120383, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40909. -/
noncomputable def v40909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120383 group7_120383_valid 9 ⟨7, 120383, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40910. -/
noncomputable def v40910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120383 group7_120383_valid 10 ⟨7, 120383, 9, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 120443. -/
noncomputable def group7Mask120443 : List PatternKey := [⟨7, 120443, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 120443, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120443, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120443, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120443, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120443, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120443, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120443, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120443, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120443, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120443, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120443, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120443, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120443, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120443, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120443, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120443, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120443, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120443, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120443, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120443, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120443, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120443, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120443, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120443, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120443, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120443, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120443, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120443, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120443, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120443, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120443, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120443, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120443, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120443, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120443, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120443, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120443, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120443, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120443, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120443, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120443, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120443, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_120443_valid : ∀ k ∈ group7Mask120443, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (120443 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 40911. -/
noncomputable def v40911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 0 ⟨7, 120443, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40912. -/
noncomputable def v40912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 1 ⟨7, 120443, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40913. -/
noncomputable def v40913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 2 ⟨7, 120443, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40914. -/
noncomputable def v40914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 3 ⟨7, 120443, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40915. -/
noncomputable def v40915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 4 ⟨7, 120443, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40916. -/
noncomputable def v40916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 5 ⟨7, 120443, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40917. -/
noncomputable def v40917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 6 ⟨7, 120443, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40918. -/
noncomputable def v40918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 7 ⟨7, 120443, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40919. -/
noncomputable def v40919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 8 ⟨7, 120443, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40920. -/
noncomputable def v40920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 9 ⟨7, 120443, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40921. -/
noncomputable def v40921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 10 ⟨7, 120443, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40922. -/
noncomputable def v40922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 11 ⟨7, 120443, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40923. -/
noncomputable def v40923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 12 ⟨7, 120443, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40924. -/
noncomputable def v40924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 13 ⟨7, 120443, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40925. -/
noncomputable def v40925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 14 ⟨7, 120443, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40926. -/
noncomputable def v40926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 15 ⟨7, 120443, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40927. -/
noncomputable def v40927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 16 ⟨7, 120443, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40928. -/
noncomputable def v40928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 17 ⟨7, 120443, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40929. -/
noncomputable def v40929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 18 ⟨7, 120443, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40930. -/
noncomputable def v40930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 19 ⟨7, 120443, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40931. -/
noncomputable def v40931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 20 ⟨7, 120443, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40932. -/
noncomputable def v40932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 21 ⟨7, 120443, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40933. -/
noncomputable def v40933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 22 ⟨7, 120443, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40934. -/
noncomputable def v40934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 23 ⟨7, 120443, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40935. -/
noncomputable def v40935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 24 ⟨7, 120443, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40936. -/
noncomputable def v40936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 25 ⟨7, 120443, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40937. -/
noncomputable def v40937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 26 ⟨7, 120443, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40938. -/
noncomputable def v40938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 27 ⟨7, 120443, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40939. -/
noncomputable def v40939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 28 ⟨7, 120443, 6, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40940. -/
noncomputable def v40940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 29 ⟨7, 120443, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40941. -/
noncomputable def v40941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 30 ⟨7, 120443, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40942. -/
noncomputable def v40942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 31 ⟨7, 120443, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40943. -/
noncomputable def v40943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 32 ⟨7, 120443, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40944. -/
noncomputable def v40944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 33 ⟨7, 120443, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40945. -/
noncomputable def v40945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 34 ⟨7, 120443, 9, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40946. -/
noncomputable def v40946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 35 ⟨7, 120443, 9, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40947. -/
noncomputable def v40947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 36 ⟨7, 120443, 9, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40948. -/
noncomputable def v40948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 37 ⟨7, 120443, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40949. -/
noncomputable def v40949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 38 ⟨7, 120443, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40950. -/
noncomputable def v40950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 39 ⟨7, 120443, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40951. -/
noncomputable def v40951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 40 ⟨7, 120443, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40952. -/
noncomputable def v40952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 41 ⟨7, 120443, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40953. -/
noncomputable def v40953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120443 group7_120443_valid 42 ⟨7, 120443, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 120444. -/
noncomputable def group7Mask120444 : List PatternKey := [⟨7, 120444, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 120444, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120444, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120444, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120444, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120444, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120444, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120444, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120444, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120444, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120444, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120444, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120444, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120444, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120444, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120444, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120444, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120444, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120444, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120444, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120444, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120444, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120444, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120444, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120444, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120444, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120444, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120444, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120444, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120444, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120444, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120444, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120444, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120444, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120444, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120444, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120444, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120444, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_120444_valid : ∀ k ∈ group7Mask120444, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (120444 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 40954. -/
noncomputable def v40954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 0 ⟨7, 120444, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40955. -/
noncomputable def v40955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 1 ⟨7, 120444, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40956. -/
noncomputable def v40956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 2 ⟨7, 120444, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40957. -/
noncomputable def v40957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 3 ⟨7, 120444, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40958. -/
noncomputable def v40958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 4 ⟨7, 120444, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40959. -/
noncomputable def v40959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 5 ⟨7, 120444, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40960. -/
noncomputable def v40960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 6 ⟨7, 120444, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40961. -/
noncomputable def v40961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 7 ⟨7, 120444, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40962. -/
noncomputable def v40962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 8 ⟨7, 120444, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40963. -/
noncomputable def v40963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 9 ⟨7, 120444, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40964. -/
noncomputable def v40964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 10 ⟨7, 120444, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40965. -/
noncomputable def v40965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 11 ⟨7, 120444, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40966. -/
noncomputable def v40966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 12 ⟨7, 120444, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40967. -/
noncomputable def v40967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 13 ⟨7, 120444, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40968. -/
noncomputable def v40968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 14 ⟨7, 120444, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40969. -/
noncomputable def v40969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 15 ⟨7, 120444, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40970. -/
noncomputable def v40970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 16 ⟨7, 120444, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40971. -/
noncomputable def v40971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 17 ⟨7, 120444, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40972. -/
noncomputable def v40972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 18 ⟨7, 120444, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40973. -/
noncomputable def v40973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 19 ⟨7, 120444, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40974. -/
noncomputable def v40974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 20 ⟨7, 120444, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40975. -/
noncomputable def v40975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 21 ⟨7, 120444, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40976. -/
noncomputable def v40976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 22 ⟨7, 120444, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40977. -/
noncomputable def v40977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 23 ⟨7, 120444, 6, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40978. -/
noncomputable def v40978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 24 ⟨7, 120444, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40979. -/
noncomputable def v40979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 25 ⟨7, 120444, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40980. -/
noncomputable def v40980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 26 ⟨7, 120444, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40981. -/
noncomputable def v40981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 27 ⟨7, 120444, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40982. -/
noncomputable def v40982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 28 ⟨7, 120444, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40983. -/
noncomputable def v40983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 29 ⟨7, 120444, 9, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40984. -/
noncomputable def v40984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 30 ⟨7, 120444, 9, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40985. -/
noncomputable def v40985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 31 ⟨7, 120444, 9, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40986. -/
noncomputable def v40986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 32 ⟨7, 120444, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40987. -/
noncomputable def v40987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 33 ⟨7, 120444, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40988. -/
noncomputable def v40988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 34 ⟨7, 120444, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40989. -/
noncomputable def v40989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 35 ⟨7, 120444, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40990. -/
noncomputable def v40990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 36 ⟨7, 120444, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 40991. -/
noncomputable def v40991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120444 group7_120444_valid 37 ⟨7, 120444, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
end EN.Certificate.SharedKeys
