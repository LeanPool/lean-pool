/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The canonical keys on 6 active vertices and adjacency mask 8157. -/
noncomputable def group6Mask8157 : List PatternKey := [⟨6, 8157, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    8157, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8157, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8157, 0, 0, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 8157, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8157, 0, 2, #[0, 0, 0, 0, 0, 0]⟩,
    ⟨6, 8157, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8157, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8157, 0, 2,
    #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8157, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8157, 0, 2, #[0, 1, 0, 0, 0,
    0]⟩, ⟨6, 8157, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8157, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8157,
    0, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8157, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8157, 0, 4, #[0, 0, 1,
    0, 0, 0]⟩, ⟨6, 8157, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8157, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    8157, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8157, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8157, 0, 9, #[0,
    0, 0, 0, 1, 0]⟩, ⟨6, 8157, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8157, 0, 9, #[0, 0, 1, 0, 0, 0]⟩,
    ⟨6, 8157, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8157, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8157, 0,
    11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8157, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8157, 0, 11, #[0, 0, 1,
    0, 0, 0]⟩, ⟨6, 8157, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8157, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    8157, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8157, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8157, 2, 2, #[
    0, 0, 0, 0, 0, 0]⟩, ⟨6, 8157, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8157, 2, 2, #[0, 0, 0, 0, 1, 0
    ]⟩, ⟨6, 8157, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8157, 2,
    3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8157, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8157, 2, 3, #[0, 0, 1, 0,
    0, 0]⟩, ⟨6, 8157, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8157, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    8157, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8157, 2, 4, #[0,
    0, 0, 0, 1, 0]⟩, ⟨6, 8157, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8157, 2, 4, #[0, 0, 1, 0, 0, 0]⟩,
    ⟨6, 8157, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8157, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8157, 2, 7,
    #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8157, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8157, 2, 7, #[0, 0, 0, 0, 1,
    0]⟩, ⟨6, 8157, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8157, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8157,
    2, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8157, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8157, 2, 8, #[0, 0, 1,
    0, 0, 0]⟩, ⟨6, 8157, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8157, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    8157, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8157, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8157, 2, 11,
    #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8157, 2, 11, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8157, 4, 4, #[0, 0, 0, 0,
    0, 0]⟩, ⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8157, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    8157, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8157, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8157, 4, 4, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0, 1]⟩,
    ⟨6, 8157, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8157, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8157, 4, 8,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8157, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8157, 4, 9, #[0, 0, 0, 0, 0,
    1]⟩, ⟨6, 8157, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8157, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8157,
    4, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8157, 4, 11, #[0, 0,
    0, 0, 1, 0]⟩, ⟨6, 8157, 4, 11, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8157, 4, 11, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 8157, 4, 11, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8157, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8157, 11,
    11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8157, 11, 11, #[0, 0, 0, 0, 1, 0]⟩]
theorem group6_8157_valid : ∀ k ∈ group6Mask8157, ∃ K, serialize K = k :=
  sharedTargetsWithActionsOK_sound (8157 : ActiveMask 4) (ReplayMin.Minimum6.minimum _ (by
    decide +kernel)) ReplayCompact.Counts6.actions149 ReplayCompact.Counts6.actionsOK149 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 15422. -/
noncomputable def v15422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 0 ⟨6, 8157, 0, 0, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15423. -/
noncomputable def v15423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 1 ⟨6, 8157, 0, 0, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15424. -/
noncomputable def v15424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 2 ⟨6, 8157, 0, 0, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15425. -/
noncomputable def v15425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 3 ⟨6, 8157, 0, 0, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15426. -/
noncomputable def v15426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 4 ⟨6, 8157, 0, 0, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15427. -/
noncomputable def v15427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 5 ⟨6, 8157, 0, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15428. -/
noncomputable def v15428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 6 ⟨6, 8157, 0, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15429. -/
noncomputable def v15429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 7 ⟨6, 8157, 0, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15430. -/
noncomputable def v15430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 8 ⟨6, 8157, 0, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15431. -/
noncomputable def v15431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 9 ⟨6, 8157, 0, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15432. -/
noncomputable def v15432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 10 ⟨6, 8157, 0, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15433. -/
noncomputable def v15433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 11 ⟨6, 8157, 0, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15434. -/
noncomputable def v15434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 12 ⟨6, 8157, 0, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15435. -/
noncomputable def v15435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 13 ⟨6, 8157, 0, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15436. -/
noncomputable def v15436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 14 ⟨6, 8157, 0, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15437. -/
noncomputable def v15437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 15 ⟨6, 8157, 0, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15438. -/
noncomputable def v15438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 16 ⟨6, 8157, 0, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15439. -/
noncomputable def v15439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 17 ⟨6, 8157, 0, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15440. -/
noncomputable def v15440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 18 ⟨6, 8157, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15441. -/
noncomputable def v15441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 19 ⟨6, 8157, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15442. -/
noncomputable def v15442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 20 ⟨6, 8157, 0, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15443. -/
noncomputable def v15443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 21 ⟨6, 8157, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15444. -/
noncomputable def v15444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 22 ⟨6, 8157, 0, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15445. -/
noncomputable def v15445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 23 ⟨6, 8157, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15446. -/
noncomputable def v15446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 24 ⟨6, 8157, 0, 11, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15447. -/
noncomputable def v15447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 25 ⟨6, 8157, 0, 11, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15448. -/
noncomputable def v15448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 26 ⟨6, 8157, 0, 11, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15449. -/
noncomputable def v15449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 27 ⟨6, 8157, 0, 11, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15450. -/
noncomputable def v15450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 28 ⟨6, 8157, 0, 11, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15451. -/
noncomputable def v15451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 29 ⟨6, 8157, 0, 12, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15452. -/
noncomputable def v15452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 30 ⟨6, 8157, 0, 12, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15453. -/
noncomputable def v15453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 31 ⟨6, 8157, 0, 12, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15454. -/
noncomputable def v15454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 32 ⟨6, 8157, 2, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15455. -/
noncomputable def v15455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 33 ⟨6, 8157, 2, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15456. -/
noncomputable def v15456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 34 ⟨6, 8157, 2, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15457. -/
noncomputable def v15457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 35 ⟨6, 8157, 2, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15458. -/
noncomputable def v15458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 36 ⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15459. -/
noncomputable def v15459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 37 ⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15460. -/
noncomputable def v15460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 38 ⟨6, 8157, 2, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15461. -/
noncomputable def v15461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 39 ⟨6, 8157, 2, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15462. -/
noncomputable def v15462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 40 ⟨6, 8157, 2, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15463. -/
noncomputable def v15463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 41 ⟨6, 8157, 2, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15464. -/
noncomputable def v15464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 42 ⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15465. -/
noncomputable def v15465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 43 ⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15466. -/
noncomputable def v15466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 44 ⟨6, 8157, 2, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15467. -/
noncomputable def v15467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 45 ⟨6, 8157, 2, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15468. -/
noncomputable def v15468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 46 ⟨6, 8157, 2, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15469. -/
noncomputable def v15469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 47 ⟨6, 8157, 2, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15470. -/
noncomputable def v15470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 48 ⟨6, 8157, 2, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15471. -/
noncomputable def v15471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 49 ⟨6, 8157, 2, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15472. -/
noncomputable def v15472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 50 ⟨6, 8157, 2, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15473. -/
noncomputable def v15473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 51 ⟨6, 8157, 2, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15474. -/
noncomputable def v15474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 52 ⟨6, 8157, 2, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15475. -/
noncomputable def v15475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 53 ⟨6, 8157, 2, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15476. -/
noncomputable def v15476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 54 ⟨6, 8157, 2, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15477. -/
noncomputable def v15477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 55 ⟨6, 8157, 2, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15478. -/
noncomputable def v15478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 56 ⟨6, 8157, 2, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15479. -/
noncomputable def v15479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 57 ⟨6, 8157, 2, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15480. -/
noncomputable def v15480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 58 ⟨6, 8157, 2, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15481. -/
noncomputable def v15481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 59 ⟨6, 8157, 2, 11, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15482. -/
noncomputable def v15482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 60 ⟨6, 8157, 2, 11, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15483. -/
noncomputable def v15483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 61 ⟨6, 8157, 2, 11, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15484. -/
noncomputable def v15484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 62 ⟨6, 8157, 2, 11, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15485. -/
noncomputable def v15485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 63 ⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15486. -/
noncomputable def v15486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 64 ⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15487. -/
noncomputable def v15487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 65 ⟨6, 8157, 4, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15488. -/
noncomputable def v15488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 66 ⟨6, 8157, 4, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15489. -/
noncomputable def v15489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 67 ⟨6, 8157, 4, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15490. -/
noncomputable def v15490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 68 ⟨6, 8157, 4, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15491. -/
noncomputable def v15491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 69 ⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15492. -/
noncomputable def v15492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 70 ⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15493. -/
noncomputable def v15493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 71 ⟨6, 8157, 4, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15494. -/
noncomputable def v15494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 72 ⟨6, 8157, 4, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15495. -/
noncomputable def v15495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 73 ⟨6, 8157, 4, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15496. -/
noncomputable def v15496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 74 ⟨6, 8157, 4, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15497. -/
noncomputable def v15497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 75 ⟨6, 8157, 4, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15498. -/
noncomputable def v15498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 76 ⟨6, 8157, 4, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15499. -/
noncomputable def v15499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 77 ⟨6, 8157, 4, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15500. -/
noncomputable def v15500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 78 ⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15501. -/
noncomputable def v15501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 79 ⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15502. -/
noncomputable def v15502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 80 ⟨6, 8157, 4, 11, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15503. -/
noncomputable def v15503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 81 ⟨6, 8157, 4, 11, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15504. -/
noncomputable def v15504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 82 ⟨6, 8157, 4, 11, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15505. -/
noncomputable def v15505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 83 ⟨6, 8157, 4, 11, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15506. -/
noncomputable def v15506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 84 ⟨6, 8157, 11, 11, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15507. -/
noncomputable def v15507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 85 ⟨6, 8157, 11, 11, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15508. -/
noncomputable def v15508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask8157 group6_8157_valid 86 ⟨6, 8157, 11, 11, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
end EN.Certificate.SharedKeys
