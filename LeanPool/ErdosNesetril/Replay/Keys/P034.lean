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
/-- The canonical keys on 7 active vertices and adjacency mask 7103. -/
noncomputable def group7Mask7103 : List PatternKey := [⟨7, 7103, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7103, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 0,
    4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 0, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7103, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7103, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7103, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103,
    1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 1, 11, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 2, 3, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 2, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 7103, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7103, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 2,
    12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 4, 5, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7103, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7103, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 7,
    8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 7, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7103, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 11, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 7103, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7103_valid : ∀ k ∈ group7Mask7103, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7103 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 19293. -/
noncomputable def v19293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 0 ⟨7, 7103, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19294. -/
noncomputable def v19294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 1 ⟨7, 7103, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19295. -/
noncomputable def v19295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 2 ⟨7, 7103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19296. -/
noncomputable def v19296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 3 ⟨7, 7103, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19297. -/
noncomputable def v19297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 4 ⟨7, 7103, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19298. -/
noncomputable def v19298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 5 ⟨7, 7103, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19299. -/
noncomputable def v19299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 6 ⟨7, 7103, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19300. -/
noncomputable def v19300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 7 ⟨7, 7103, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19301. -/
noncomputable def v19301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 8 ⟨7, 7103, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19302. -/
noncomputable def v19302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 9 ⟨7, 7103, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19303. -/
noncomputable def v19303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 10 ⟨7, 7103, 1, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19304. -/
noncomputable def v19304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 11 ⟨7, 7103, 1, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19305. -/
noncomputable def v19305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 12 ⟨7, 7103, 1, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19306. -/
noncomputable def v19306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 13 ⟨7, 7103, 1, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19307. -/
noncomputable def v19307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 14 ⟨7, 7103, 1, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19308. -/
noncomputable def v19308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 15 ⟨7, 7103, 2, 2, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19309. -/
noncomputable def v19309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 16 ⟨7, 7103, 2, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19310. -/
noncomputable def v19310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 17 ⟨7, 7103, 2, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19311. -/
noncomputable def v19311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 18 ⟨7, 7103, 2, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19312. -/
noncomputable def v19312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 19 ⟨7, 7103, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19313. -/
noncomputable def v19313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 20 ⟨7, 7103, 2, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19314. -/
noncomputable def v19314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 21 ⟨7, 7103, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19315. -/
noncomputable def v19315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 22 ⟨7, 7103, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19316. -/
noncomputable def v19316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 23 ⟨7, 7103, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19317. -/
noncomputable def v19317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 24 ⟨7, 7103, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19318. -/
noncomputable def v19318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 25 ⟨7, 7103, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19319. -/
noncomputable def v19319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 26 ⟨7, 7103, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19320. -/
noncomputable def v19320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 27 ⟨7, 7103, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19321. -/
noncomputable def v19321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 28 ⟨7, 7103, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19322. -/
noncomputable def v19322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 29 ⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19323. -/
noncomputable def v19323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 30 ⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19324. -/
noncomputable def v19324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 31 ⟨7, 7103, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19325. -/
noncomputable def v19325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 32 ⟨7, 7103, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19326. -/
noncomputable def v19326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 33 ⟨7, 7103, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19327. -/
noncomputable def v19327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 34 ⟨7, 7103, 7, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19328. -/
noncomputable def v19328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 35 ⟨7, 7103, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19329. -/
noncomputable def v19329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 36 ⟨7, 7103, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19330. -/
noncomputable def v19330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 37 ⟨7, 7103, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19331. -/
noncomputable def v19331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 38 ⟨7, 7103, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19332. -/
noncomputable def v19332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 39 ⟨7, 7103, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19333. -/
noncomputable def v19333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 40 ⟨7, 7103, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19334. -/
noncomputable def v19334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7103 group7_7103_valid 41 ⟨7, 7103, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7150. -/
noncomputable def group7Mask7150 : List PatternKey := [⟨7, 7150, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7150, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7150, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7150, 1,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7150, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7150, 1, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7150, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7150, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7150, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7150, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7150, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7150, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7150,
    2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7150, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7150, 2, 12, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7150, 5, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7150, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7150, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7150, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7150_valid : ∀ k ∈ group7Mask7150, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7150 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 19335. -/
noncomputable def v19335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7150 group7_7150_valid 0 ⟨7, 7150, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19336. -/
noncomputable def v19336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7150 group7_7150_valid 1 ⟨7, 7150, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19337. -/
noncomputable def v19337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7150 group7_7150_valid 2 ⟨7, 7150, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19338. -/
noncomputable def v19338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7150 group7_7150_valid 3 ⟨7, 7150, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19339. -/
noncomputable def v19339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7150 group7_7150_valid 4 ⟨7, 7150, 1, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19340. -/
noncomputable def v19340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7150 group7_7150_valid 5 ⟨7, 7150, 1, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19341. -/
noncomputable def v19341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7150 group7_7150_valid 6 ⟨7, 7150, 1, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19342. -/
noncomputable def v19342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7150 group7_7150_valid 7 ⟨7, 7150, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19343. -/
noncomputable def v19343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7150 group7_7150_valid 8 ⟨7, 7150, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19344. -/
noncomputable def v19344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7150 group7_7150_valid 9 ⟨7, 7150, 2, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19345. -/
noncomputable def v19345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7150 group7_7150_valid 10 ⟨7, 7150, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19346. -/
noncomputable def v19346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7150 group7_7150_valid 11 ⟨7, 7150, 2, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19347. -/
noncomputable def v19347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7150 group7_7150_valid 12 ⟨7, 7150, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19348. -/
noncomputable def v19348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7150 group7_7150_valid 13 ⟨7, 7150, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19349. -/
noncomputable def v19349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7150 group7_7150_valid 14 ⟨7, 7150, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19350. -/
noncomputable def v19350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7150 group7_7150_valid 15 ⟨7, 7150, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19351. -/
noncomputable def v19351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7150 group7_7150_valid 16 ⟨7, 7150, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19352. -/
noncomputable def v19352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7150 group7_7150_valid 17 ⟨7, 7150, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19353. -/
noncomputable def v19353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7150 group7_7150_valid 18 ⟨7, 7150, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19354. -/
noncomputable def v19354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7150 group7_7150_valid 19 ⟨7, 7150, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7151. -/
noncomputable def group7Mask7151 : List PatternKey := [⟨7, 7151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7151, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7151, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7151, 0,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7151, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7151, 1, 1, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7151, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7151, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7151, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7151, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7151, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7151, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7151,
    2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7151, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7151, 2, 5, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7151, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7151, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7151, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7151, 2, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 7151, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7151, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7151, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7151, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7151, 11,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7151, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7151_valid : ∀ k ∈ group7Mask7151, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7151 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 19355. -/
noncomputable def v19355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7151 group7_7151_valid 0 ⟨7, 7151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19356. -/
noncomputable def v19356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7151 group7_7151_valid 1 ⟨7, 7151, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19357. -/
noncomputable def v19357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7151 group7_7151_valid 2 ⟨7, 7151, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19358. -/
noncomputable def v19358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7151 group7_7151_valid 3 ⟨7, 7151, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19359. -/
noncomputable def v19359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7151 group7_7151_valid 4 ⟨7, 7151, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19360. -/
noncomputable def v19360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7151 group7_7151_valid 5 ⟨7, 7151, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19361. -/
noncomputable def v19361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7151 group7_7151_valid 6 ⟨7, 7151, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19362. -/
noncomputable def v19362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7151 group7_7151_valid 7 ⟨7, 7151, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19363. -/
noncomputable def v19363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7151 group7_7151_valid 8 ⟨7, 7151, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19364. -/
noncomputable def v19364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7151 group7_7151_valid 9 ⟨7, 7151, 1, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19365. -/
noncomputable def v19365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7151 group7_7151_valid 10 ⟨7, 7151, 1, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19366. -/
noncomputable def v19366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7151 group7_7151_valid 11 ⟨7, 7151, 1, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19367. -/
noncomputable def v19367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7151 group7_7151_valid 12 ⟨7, 7151, 2, 2, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19368. -/
noncomputable def v19368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7151 group7_7151_valid 13 ⟨7, 7151, 2, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19369. -/
noncomputable def v19369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7151 group7_7151_valid 14 ⟨7, 7151, 2, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19370. -/
noncomputable def v19370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7151 group7_7151_valid 15 ⟨7, 7151, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19371. -/
noncomputable def v19371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7151 group7_7151_valid 16 ⟨7, 7151, 2, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19372. -/
noncomputable def v19372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7151 group7_7151_valid 17 ⟨7, 7151, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19373. -/
noncomputable def v19373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7151 group7_7151_valid 18 ⟨7, 7151, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19374. -/
noncomputable def v19374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7151 group7_7151_valid 19 ⟨7, 7151, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19375. -/
noncomputable def v19375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7151 group7_7151_valid 20 ⟨7, 7151, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19376. -/
noncomputable def v19376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7151 group7_7151_valid 21 ⟨7, 7151, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19377. -/
noncomputable def v19377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7151 group7_7151_valid 22 ⟨7, 7151, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19378. -/
noncomputable def v19378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7151 group7_7151_valid 23 ⟨7, 7151, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19379. -/
noncomputable def v19379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7151 group7_7151_valid 24 ⟨7, 7151, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7152. -/
noncomputable def group7Mask7152 : List PatternKey := [⟨7, 7152, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7152, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7152, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7152, 4,
    7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7152, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7152, 4, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7152, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7152, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7152, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7152, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7152, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7152, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7152,
    6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7152, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7152, 6, 11, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7152, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7152, 7, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7152, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7152, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 7152, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7152, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7152, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7152, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7152,
    11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7152_valid : ∀ k ∈ group7Mask7152, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7152 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 19380. -/
noncomputable def v19380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7152 group7_7152_valid 0 ⟨7, 7152, 4, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19381. -/
noncomputable def v19381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7152 group7_7152_valid 1 ⟨7, 7152, 4, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19382. -/
noncomputable def v19382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7152 group7_7152_valid 2 ⟨7, 7152, 4, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19383. -/
noncomputable def v19383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7152 group7_7152_valid 3 ⟨7, 7152, 4, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19384. -/
noncomputable def v19384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7152 group7_7152_valid 4 ⟨7, 7152, 4, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19385. -/
noncomputable def v19385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7152 group7_7152_valid 5 ⟨7, 7152, 4, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19386. -/
noncomputable def v19386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7152 group7_7152_valid 6 ⟨7, 7152, 5, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19387. -/
noncomputable def v19387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7152 group7_7152_valid 7 ⟨7, 7152, 5, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19388. -/
noncomputable def v19388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7152 group7_7152_valid 8 ⟨7, 7152, 5, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19389. -/
noncomputable def v19389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7152 group7_7152_valid 9 ⟨7, 7152, 5, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19390. -/
noncomputable def v19390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7152 group7_7152_valid 10 ⟨7, 7152, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19391. -/
noncomputable def v19391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7152 group7_7152_valid 11 ⟨7, 7152, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19392. -/
noncomputable def v19392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7152 group7_7152_valid 12 ⟨7, 7152, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19393. -/
noncomputable def v19393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7152 group7_7152_valid 13 ⟨7, 7152, 6, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19394. -/
noncomputable def v19394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7152 group7_7152_valid 14 ⟨7, 7152, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19395. -/
noncomputable def v19395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7152 group7_7152_valid 15 ⟨7, 7152, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19396. -/
noncomputable def v19396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7152 group7_7152_valid 16 ⟨7, 7152, 7, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19397. -/
noncomputable def v19397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7152 group7_7152_valid 17 ⟨7, 7152, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19398. -/
noncomputable def v19398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7152 group7_7152_valid 18 ⟨7, 7152, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19399. -/
noncomputable def v19399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7152 group7_7152_valid 19 ⟨7, 7152, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19400. -/
noncomputable def v19400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7152 group7_7152_valid 20 ⟨7, 7152, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19401. -/
noncomputable def v19401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7152 group7_7152_valid 21 ⟨7, 7152, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19402. -/
noncomputable def v19402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7152 group7_7152_valid 22 ⟨7, 7152, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19403. -/
noncomputable def v19403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7152 group7_7152_valid 23 ⟨7, 7152, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7153. -/
noncomputable def group7Mask7153 : List PatternKey := [⟨7, 7153, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7153, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153, 0,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153, 0, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7153, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7153, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7153, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153,
    4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153, 5, 6, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153, 5, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7153, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153, 6, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 7153, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7153, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153, 7,
    8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153, 7, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7153, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153, 11, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 7153, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7153_valid : ∀ k ∈ group7Mask7153, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7153 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 19404. -/
noncomputable def v19404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7153 group7_7153_valid 0 ⟨7, 7153, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19405. -/
noncomputable def v19405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7153 group7_7153_valid 1 ⟨7, 7153, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19406. -/
noncomputable def v19406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7153 group7_7153_valid 2 ⟨7, 7153, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19407. -/
noncomputable def v19407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7153 group7_7153_valid 3 ⟨7, 7153, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19408. -/
noncomputable def v19408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7153 group7_7153_valid 4 ⟨7, 7153, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19409. -/
noncomputable def v19409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7153 group7_7153_valid 5 ⟨7, 7153, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19410. -/
noncomputable def v19410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7153 group7_7153_valid 6 ⟨7, 7153, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19411. -/
noncomputable def v19411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7153 group7_7153_valid 7 ⟨7, 7153, 4, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19412. -/
noncomputable def v19412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7153 group7_7153_valid 8 ⟨7, 7153, 4, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19413. -/
noncomputable def v19413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7153 group7_7153_valid 9 ⟨7, 7153, 4, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19414. -/
noncomputable def v19414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7153 group7_7153_valid 10 ⟨7, 7153, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19415. -/
noncomputable def v19415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7153 group7_7153_valid 11 ⟨7, 7153, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19416. -/
noncomputable def v19416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7153 group7_7153_valid 12 ⟨7, 7153, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19417. -/
noncomputable def v19417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7153 group7_7153_valid 13 ⟨7, 7153, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19418. -/
noncomputable def v19418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7153 group7_7153_valid 14 ⟨7, 7153, 5, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19419. -/
noncomputable def v19419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7153 group7_7153_valid 15 ⟨7, 7153, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19420. -/
noncomputable def v19420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7153 group7_7153_valid 16 ⟨7, 7153, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19421. -/
noncomputable def v19421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7153 group7_7153_valid 17 ⟨7, 7153, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19422. -/
noncomputable def v19422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7153 group7_7153_valid 18 ⟨7, 7153, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19423. -/
noncomputable def v19423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7153 group7_7153_valid 19 ⟨7, 7153, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19424. -/
noncomputable def v19424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7153 group7_7153_valid 20 ⟨7, 7153, 6, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19425. -/
noncomputable def v19425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7153 group7_7153_valid 21 ⟨7, 7153, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19426. -/
noncomputable def v19426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7153 group7_7153_valid 22 ⟨7, 7153, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19427. -/
noncomputable def v19427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7153 group7_7153_valid 23 ⟨7, 7153, 7, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19428. -/
noncomputable def v19428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7153 group7_7153_valid 24 ⟨7, 7153, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19429. -/
noncomputable def v19429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7153 group7_7153_valid 25 ⟨7, 7153, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19430. -/
noncomputable def v19430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7153 group7_7153_valid 26 ⟨7, 7153, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19431. -/
noncomputable def v19431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7153 group7_7153_valid 27 ⟨7, 7153, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19432. -/
noncomputable def v19432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7153 group7_7153_valid 28 ⟨7, 7153, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19433. -/
noncomputable def v19433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7153 group7_7153_valid 29 ⟨7, 7153, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19434. -/
noncomputable def v19434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7153 group7_7153_valid 30 ⟨7, 7153, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7154. -/
noncomputable def group7Mask7154 : List PatternKey := [⟨7, 7154, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7154, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7154, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7154, 1,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7154, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7154, 1, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7154, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7154, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7154, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7154, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7154, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7154, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7154,
    4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7154, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7154, 5, 6, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7154, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7154, 5, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7154, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7154, 6, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 7154, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7154, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7154, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7154, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7154, 7,
    8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7154, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7154, 7, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7154, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7154, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7154, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7154, 11, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 7154, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7154_valid : ∀ k ∈ group7Mask7154, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7154 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 19435. -/
noncomputable def v19435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7154 group7_7154_valid 0 ⟨7, 7154, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19436. -/
noncomputable def v19436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7154 group7_7154_valid 1 ⟨7, 7154, 1, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19437. -/
noncomputable def v19437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7154 group7_7154_valid 2 ⟨7, 7154, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19438. -/
noncomputable def v19438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7154 group7_7154_valid 3 ⟨7, 7154, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19439. -/
noncomputable def v19439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7154 group7_7154_valid 4 ⟨7, 7154, 1, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19440. -/
noncomputable def v19440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7154 group7_7154_valid 5 ⟨7, 7154, 1, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19441. -/
noncomputable def v19441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7154 group7_7154_valid 6 ⟨7, 7154, 1, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19442. -/
noncomputable def v19442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7154 group7_7154_valid 7 ⟨7, 7154, 4, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19443. -/
noncomputable def v19443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7154 group7_7154_valid 8 ⟨7, 7154, 4, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19444. -/
noncomputable def v19444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7154 group7_7154_valid 9 ⟨7, 7154, 4, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19445. -/
noncomputable def v19445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7154 group7_7154_valid 10 ⟨7, 7154, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19446. -/
noncomputable def v19446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7154 group7_7154_valid 11 ⟨7, 7154, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19447. -/
noncomputable def v19447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7154 group7_7154_valid 12 ⟨7, 7154, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19448. -/
noncomputable def v19448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7154 group7_7154_valid 13 ⟨7, 7154, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19449. -/
noncomputable def v19449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7154 group7_7154_valid 14 ⟨7, 7154, 5, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19450. -/
noncomputable def v19450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7154 group7_7154_valid 15 ⟨7, 7154, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19451. -/
noncomputable def v19451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7154 group7_7154_valid 16 ⟨7, 7154, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19452. -/
noncomputable def v19452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7154 group7_7154_valid 17 ⟨7, 7154, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19453. -/
noncomputable def v19453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7154 group7_7154_valid 18 ⟨7, 7154, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19454. -/
noncomputable def v19454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7154 group7_7154_valid 19 ⟨7, 7154, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19455. -/
noncomputable def v19455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7154 group7_7154_valid 20 ⟨7, 7154, 6, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19456. -/
noncomputable def v19456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7154 group7_7154_valid 21 ⟨7, 7154, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19457. -/
noncomputable def v19457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7154 group7_7154_valid 22 ⟨7, 7154, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19458. -/
noncomputable def v19458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7154 group7_7154_valid 23 ⟨7, 7154, 7, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19459. -/
noncomputable def v19459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7154 group7_7154_valid 24 ⟨7, 7154, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19460. -/
noncomputable def v19460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7154 group7_7154_valid 25 ⟨7, 7154, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19461. -/
noncomputable def v19461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7154 group7_7154_valid 26 ⟨7, 7154, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19462. -/
noncomputable def v19462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7154 group7_7154_valid 27 ⟨7, 7154, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19463. -/
noncomputable def v19463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7154 group7_7154_valid 28 ⟨7, 7154, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19464. -/
noncomputable def v19464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7154 group7_7154_valid 29 ⟨7, 7154, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19465. -/
noncomputable def v19465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7154 group7_7154_valid 30 ⟨7, 7154, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7155. -/
noncomputable def group7Mask7155 : List PatternKey := [⟨7, 7155, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7155, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 0,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 0, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7155, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7155, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7155, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155,
    1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 1, 11, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 4, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7155, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 7155, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7155, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 5,
    7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 5, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7155, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 6, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 7155, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7155, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 7,
    12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 9, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 11, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩]
theorem group7_7155_valid : ∀ k ∈ group7Mask7155, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7155 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 19466. -/
noncomputable def v19466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 0 ⟨7, 7155, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19467. -/
noncomputable def v19467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 1 ⟨7, 7155, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19468. -/
noncomputable def v19468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 2 ⟨7, 7155, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19469. -/
noncomputable def v19469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 3 ⟨7, 7155, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19470. -/
noncomputable def v19470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 4 ⟨7, 7155, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19471. -/
noncomputable def v19471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 5 ⟨7, 7155, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19472. -/
noncomputable def v19472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 6 ⟨7, 7155, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19473. -/
noncomputable def v19473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 7 ⟨7, 7155, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19474. -/
noncomputable def v19474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 8 ⟨7, 7155, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19475. -/
noncomputable def v19475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 9 ⟨7, 7155, 1, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19476. -/
noncomputable def v19476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 10 ⟨7, 7155, 1, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19477. -/
noncomputable def v19477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 11 ⟨7, 7155, 1, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19478. -/
noncomputable def v19478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 12 ⟨7, 7155, 1, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19479. -/
noncomputable def v19479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 13 ⟨7, 7155, 1, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19480. -/
noncomputable def v19480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 14 ⟨7, 7155, 1, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19481. -/
noncomputable def v19481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 15 ⟨7, 7155, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19482. -/
noncomputable def v19482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 16 ⟨7, 7155, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19483. -/
noncomputable def v19483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 17 ⟨7, 7155, 4, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19484. -/
noncomputable def v19484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 18 ⟨7, 7155, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19485. -/
noncomputable def v19485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 19 ⟨7, 7155, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19486. -/
noncomputable def v19486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 20 ⟨7, 7155, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19487. -/
noncomputable def v19487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 21 ⟨7, 7155, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19488. -/
noncomputable def v19488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 22 ⟨7, 7155, 5, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19489. -/
noncomputable def v19489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 23 ⟨7, 7155, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19490. -/
noncomputable def v19490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 24 ⟨7, 7155, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19491. -/
noncomputable def v19491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 25 ⟨7, 7155, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19492. -/
noncomputable def v19492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 26 ⟨7, 7155, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19493. -/
noncomputable def v19493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 27 ⟨7, 7155, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19494. -/
noncomputable def v19494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 28 ⟨7, 7155, 6, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19495. -/
noncomputable def v19495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 29 ⟨7, 7155, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19496. -/
noncomputable def v19496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 30 ⟨7, 7155, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19497. -/
noncomputable def v19497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 31 ⟨7, 7155, 7, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19498. -/
noncomputable def v19498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 32 ⟨7, 7155, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19499. -/
noncomputable def v19499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 33 ⟨7, 7155, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19500. -/
noncomputable def v19500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 34 ⟨7, 7155, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19501. -/
noncomputable def v19501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 35 ⟨7, 7155, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19502. -/
noncomputable def v19502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 36 ⟨7, 7155, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19503. -/
noncomputable def v19503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 37 ⟨7, 7155, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19504. -/
noncomputable def v19504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7155 group7_7155_valid 38 ⟨7, 7155, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7156. -/
noncomputable def group7Mask7156 : List PatternKey := [⟨7, 7156, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7156, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 2,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 2, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7156, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7156, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7156, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156,
    4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 4, 9, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7156, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7156, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156,
    5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 5, 12, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 6, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7156, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 6, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 7156, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7156, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 7,
    9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 7, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7156, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 8, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 7156, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7156, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156,
    11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7156_valid : ∀ k ∈ group7Mask7156, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7156 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 19505. -/
noncomputable def v19505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 0 ⟨7, 7156, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19506. -/
noncomputable def v19506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 1 ⟨7, 7156, 2, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19507. -/
noncomputable def v19507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 2 ⟨7, 7156, 2, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19508. -/
noncomputable def v19508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 3 ⟨7, 7156, 2, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19509. -/
noncomputable def v19509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 4 ⟨7, 7156, 2, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19510. -/
noncomputable def v19510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 5 ⟨7, 7156, 2, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19511. -/
noncomputable def v19511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 6 ⟨7, 7156, 2, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19512. -/
noncomputable def v19512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 7 ⟨7, 7156, 2, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19513. -/
noncomputable def v19513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 8 ⟨7, 7156, 2, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19514. -/
noncomputable def v19514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 9 ⟨7, 7156, 4, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19515. -/
noncomputable def v19515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 10 ⟨7, 7156, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19516. -/
noncomputable def v19516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 11 ⟨7, 7156, 4, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19517. -/
noncomputable def v19517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 12 ⟨7, 7156, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19518. -/
noncomputable def v19518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 13 ⟨7, 7156, 4, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19519. -/
noncomputable def v19519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 14 ⟨7, 7156, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19520. -/
noncomputable def v19520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 15 ⟨7, 7156, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19521. -/
noncomputable def v19521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 16 ⟨7, 7156, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19522. -/
noncomputable def v19522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 17 ⟨7, 7156, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19523. -/
noncomputable def v19523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 18 ⟨7, 7156, 5, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19524. -/
noncomputable def v19524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 19 ⟨7, 7156, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19525. -/
noncomputable def v19525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 20 ⟨7, 7156, 5, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19526. -/
noncomputable def v19526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 21 ⟨7, 7156, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19527. -/
noncomputable def v19527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 22 ⟨7, 7156, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19528. -/
noncomputable def v19528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 23 ⟨7, 7156, 5, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19529. -/
noncomputable def v19529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 24 ⟨7, 7156, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19530. -/
noncomputable def v19530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 25 ⟨7, 7156, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19531. -/
noncomputable def v19531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 26 ⟨7, 7156, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19532. -/
noncomputable def v19532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 27 ⟨7, 7156, 6, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19533. -/
noncomputable def v19533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 28 ⟨7, 7156, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19534. -/
noncomputable def v19534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 29 ⟨7, 7156, 6, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19535. -/
noncomputable def v19535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 30 ⟨7, 7156, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19536. -/
noncomputable def v19536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 31 ⟨7, 7156, 7, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19537. -/
noncomputable def v19537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 32 ⟨7, 7156, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19538. -/
noncomputable def v19538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 33 ⟨7, 7156, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19539. -/
noncomputable def v19539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 34 ⟨7, 7156, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19540. -/
noncomputable def v19540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 35 ⟨7, 7156, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19541. -/
noncomputable def v19541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 36 ⟨7, 7156, 8, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19542. -/
noncomputable def v19542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 37 ⟨7, 7156, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19543. -/
noncomputable def v19543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 38 ⟨7, 7156, 8, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19544. -/
noncomputable def v19544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 39 ⟨7, 7156, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19545. -/
noncomputable def v19545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 40 ⟨7, 7156, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19546. -/
noncomputable def v19546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 41 ⟨7, 7156, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19547. -/
noncomputable def v19547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 42 ⟨7, 7156, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19548. -/
noncomputable def v19548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 43 ⟨7, 7156, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19549. -/
noncomputable def v19549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7156 group7_7156_valid 44 ⟨7, 7156, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7157. -/
noncomputable def group7Mask7157 : List PatternKey := [⟨7, 7157, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7157, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 0,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 0, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7157, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7157, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7157, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157,
    2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 2, 7, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 2, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7157, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 2, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 7157, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7157, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 4,
    8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 4, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7157, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7157, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157,
    5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 6, 6, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 6, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7157, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 7157, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7157, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 7,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 8, 8, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7157, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 9, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 7157, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7157, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157,
    12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7157_valid : ∀ k ∈ group7Mask7157, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7157 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 19550. -/
noncomputable def v19550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 0 ⟨7, 7157, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19551. -/
noncomputable def v19551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 1 ⟨7, 7157, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19552. -/
noncomputable def v19552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 2 ⟨7, 7157, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19553. -/
noncomputable def v19553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 3 ⟨7, 7157, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19554. -/
noncomputable def v19554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 4 ⟨7, 7157, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19555. -/
noncomputable def v19555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 5 ⟨7, 7157, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19556. -/
noncomputable def v19556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 6 ⟨7, 7157, 0, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19557. -/
noncomputable def v19557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 7 ⟨7, 7157, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19558. -/
noncomputable def v19558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 8 ⟨7, 7157, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19559. -/
noncomputable def v19559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 9 ⟨7, 7157, 0, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19560. -/
noncomputable def v19560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 10 ⟨7, 7157, 2, 2, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19561. -/
noncomputable def v19561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 11 ⟨7, 7157, 2, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19562. -/
noncomputable def v19562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 12 ⟨7, 7157, 2, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19563. -/
noncomputable def v19563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 13 ⟨7, 7157, 2, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19564. -/
noncomputable def v19564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 14 ⟨7, 7157, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19565. -/
noncomputable def v19565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 15 ⟨7, 7157, 2, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19566. -/
noncomputable def v19566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 16 ⟨7, 7157, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19567. -/
noncomputable def v19567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 17 ⟨7, 7157, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19568. -/
noncomputable def v19568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 18 ⟨7, 7157, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19569. -/
noncomputable def v19569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 19 ⟨7, 7157, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19570. -/
noncomputable def v19570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 20 ⟨7, 7157, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19571. -/
noncomputable def v19571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 21 ⟨7, 7157, 4, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19572. -/
noncomputable def v19572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 22 ⟨7, 7157, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19573. -/
noncomputable def v19573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 23 ⟨7, 7157, 4, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19574. -/
noncomputable def v19574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 24 ⟨7, 7157, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19575. -/
noncomputable def v19575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 25 ⟨7, 7157, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19576. -/
noncomputable def v19576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 26 ⟨7, 7157, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19577. -/
noncomputable def v19577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 27 ⟨7, 7157, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19578. -/
noncomputable def v19578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 28 ⟨7, 7157, 5, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19579. -/
noncomputable def v19579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 29 ⟨7, 7157, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19580. -/
noncomputable def v19580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 30 ⟨7, 7157, 5, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19581. -/
noncomputable def v19581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 31 ⟨7, 7157, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19582. -/
noncomputable def v19582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 32 ⟨7, 7157, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19583. -/
noncomputable def v19583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 33 ⟨7, 7157, 5, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19584. -/
noncomputable def v19584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 34 ⟨7, 7157, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19585. -/
noncomputable def v19585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 35 ⟨7, 7157, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19586. -/
noncomputable def v19586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 36 ⟨7, 7157, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19587. -/
noncomputable def v19587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 37 ⟨7, 7157, 6, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19588. -/
noncomputable def v19588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 38 ⟨7, 7157, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19589. -/
noncomputable def v19589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 39 ⟨7, 7157, 6, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19590. -/
noncomputable def v19590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 40 ⟨7, 7157, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19591. -/
noncomputable def v19591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 41 ⟨7, 7157, 7, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19592. -/
noncomputable def v19592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 42 ⟨7, 7157, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19593. -/
noncomputable def v19593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 43 ⟨7, 7157, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19594. -/
noncomputable def v19594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 44 ⟨7, 7157, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19595. -/
noncomputable def v19595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 45 ⟨7, 7157, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19596. -/
noncomputable def v19596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 46 ⟨7, 7157, 8, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19597. -/
noncomputable def v19597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 47 ⟨7, 7157, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19598. -/
noncomputable def v19598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 48 ⟨7, 7157, 8, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19599. -/
noncomputable def v19599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 49 ⟨7, 7157, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19600. -/
noncomputable def v19600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 50 ⟨7, 7157, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19601. -/
noncomputable def v19601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 51 ⟨7, 7157, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19602. -/
noncomputable def v19602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 52 ⟨7, 7157, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19603. -/
noncomputable def v19603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 53 ⟨7, 7157, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19604. -/
noncomputable def v19604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7157 group7_7157_valid 54 ⟨7, 7157, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7158. -/
noncomputable def group7Mask7158 : List PatternKey := [⟨7, 7158, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7158, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 1,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 1, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7158, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7158, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7158, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158,
    2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 2, 7, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 2, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7158, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 2, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 7158, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7158, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 4,
    8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 4, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7158, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7158, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158,
    5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 6, 6, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 6, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7158, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 7158, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7158, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 7,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 8, 8, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7158, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 9, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 7158, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7158, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158,
    12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7158_valid : ∀ k ∈ group7Mask7158, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7158 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 19605. -/
noncomputable def v19605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 0 ⟨7, 7158, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19606. -/
noncomputable def v19606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 1 ⟨7, 7158, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19607. -/
noncomputable def v19607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 2 ⟨7, 7158, 1, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19608. -/
noncomputable def v19608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 3 ⟨7, 7158, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19609. -/
noncomputable def v19609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 4 ⟨7, 7158, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19610. -/
noncomputable def v19610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 5 ⟨7, 7158, 1, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19611. -/
noncomputable def v19611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 6 ⟨7, 7158, 1, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19612. -/
noncomputable def v19612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 7 ⟨7, 7158, 1, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19613. -/
noncomputable def v19613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 8 ⟨7, 7158, 1, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19614. -/
noncomputable def v19614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 9 ⟨7, 7158, 1, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19615. -/
noncomputable def v19615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 10 ⟨7, 7158, 2, 2, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19616. -/
noncomputable def v19616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 11 ⟨7, 7158, 2, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19617. -/
noncomputable def v19617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 12 ⟨7, 7158, 2, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19618. -/
noncomputable def v19618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 13 ⟨7, 7158, 2, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19619. -/
noncomputable def v19619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 14 ⟨7, 7158, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19620. -/
noncomputable def v19620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 15 ⟨7, 7158, 2, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19621. -/
noncomputable def v19621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 16 ⟨7, 7158, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19622. -/
noncomputable def v19622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 17 ⟨7, 7158, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19623. -/
noncomputable def v19623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 18 ⟨7, 7158, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19624. -/
noncomputable def v19624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 19 ⟨7, 7158, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19625. -/
noncomputable def v19625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 20 ⟨7, 7158, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19626. -/
noncomputable def v19626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 21 ⟨7, 7158, 4, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19627. -/
noncomputable def v19627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 22 ⟨7, 7158, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19628. -/
noncomputable def v19628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 23 ⟨7, 7158, 4, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19629. -/
noncomputable def v19629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 24 ⟨7, 7158, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19630. -/
noncomputable def v19630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 25 ⟨7, 7158, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19631. -/
noncomputable def v19631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 26 ⟨7, 7158, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19632. -/
noncomputable def v19632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 27 ⟨7, 7158, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19633. -/
noncomputable def v19633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 28 ⟨7, 7158, 5, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19634. -/
noncomputable def v19634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 29 ⟨7, 7158, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19635. -/
noncomputable def v19635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 30 ⟨7, 7158, 5, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19636. -/
noncomputable def v19636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 31 ⟨7, 7158, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19637. -/
noncomputable def v19637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 32 ⟨7, 7158, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19638. -/
noncomputable def v19638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 33 ⟨7, 7158, 5, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19639. -/
noncomputable def v19639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 34 ⟨7, 7158, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19640. -/
noncomputable def v19640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 35 ⟨7, 7158, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19641. -/
noncomputable def v19641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 36 ⟨7, 7158, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19642. -/
noncomputable def v19642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 37 ⟨7, 7158, 6, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19643. -/
noncomputable def v19643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 38 ⟨7, 7158, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19644. -/
noncomputable def v19644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 39 ⟨7, 7158, 6, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19645. -/
noncomputable def v19645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 40 ⟨7, 7158, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19646. -/
noncomputable def v19646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 41 ⟨7, 7158, 7, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19647. -/
noncomputable def v19647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 42 ⟨7, 7158, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19648. -/
noncomputable def v19648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 43 ⟨7, 7158, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19649. -/
noncomputable def v19649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 44 ⟨7, 7158, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19650. -/
noncomputable def v19650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 45 ⟨7, 7158, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19651. -/
noncomputable def v19651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 46 ⟨7, 7158, 8, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19652. -/
noncomputable def v19652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 47 ⟨7, 7158, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19653. -/
noncomputable def v19653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 48 ⟨7, 7158, 8, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19654. -/
noncomputable def v19654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 49 ⟨7, 7158, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19655. -/
noncomputable def v19655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 50 ⟨7, 7158, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19656. -/
noncomputable def v19656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 51 ⟨7, 7158, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19657. -/
noncomputable def v19657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 52 ⟨7, 7158, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19658. -/
noncomputable def v19658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 53 ⟨7, 7158, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19659. -/
noncomputable def v19659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7158 group7_7158_valid 54 ⟨7, 7158, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7159. -/
noncomputable def group7Mask7159 : List PatternKey := [⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7159, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 0,
    4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 0, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7159, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7159, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7159, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159,
    1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 1, 5, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7159, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7159, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7159, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 2,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 2, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7159, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7159, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7159, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159,
    4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 4, 8, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7159, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 5, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 7159, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7159, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 5,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 6, 6, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7159, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 6, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 7159, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7159, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 7,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 8, 8, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7159, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 9, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 7159, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7159, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159,
    12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7159_valid : ∀ k ∈ group7Mask7159, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7159 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 19660. -/
noncomputable def v19660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 0 ⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19661. -/
noncomputable def v19661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 1 ⟨7, 7159, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19662. -/
noncomputable def v19662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 2 ⟨7, 7159, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19663. -/
noncomputable def v19663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 3 ⟨7, 7159, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19664. -/
noncomputable def v19664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 4 ⟨7, 7159, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19665. -/
noncomputable def v19665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 5 ⟨7, 7159, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19666. -/
noncomputable def v19666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 6 ⟨7, 7159, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19667. -/
noncomputable def v19667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 7 ⟨7, 7159, 0, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19668. -/
noncomputable def v19668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 8 ⟨7, 7159, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19669. -/
noncomputable def v19669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 9 ⟨7, 7159, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19670. -/
noncomputable def v19670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 10 ⟨7, 7159, 0, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19671. -/
noncomputable def v19671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 11 ⟨7, 7159, 1, 1, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19672. -/
noncomputable def v19672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 12 ⟨7, 7159, 1, 2, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19673. -/
noncomputable def v19673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 13 ⟨7, 7159, 1, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19674. -/
noncomputable def v19674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 14 ⟨7, 7159, 1, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19675. -/
noncomputable def v19675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 15 ⟨7, 7159, 1, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19676. -/
noncomputable def v19676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 16 ⟨7, 7159, 1, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19677. -/
noncomputable def v19677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 17 ⟨7, 7159, 1, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19678. -/
noncomputable def v19678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 18 ⟨7, 7159, 1, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19679. -/
noncomputable def v19679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 19 ⟨7, 7159, 1, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19680. -/
noncomputable def v19680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 20 ⟨7, 7159, 1, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19681. -/
noncomputable def v19681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 21 ⟨7, 7159, 2, 2, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19682. -/
noncomputable def v19682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 22 ⟨7, 7159, 2, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19683. -/
noncomputable def v19683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 23 ⟨7, 7159, 2, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19684. -/
noncomputable def v19684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 24 ⟨7, 7159, 2, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19685. -/
noncomputable def v19685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 25 ⟨7, 7159, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19686. -/
noncomputable def v19686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 26 ⟨7, 7159, 2, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19687. -/
noncomputable def v19687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 27 ⟨7, 7159, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19688. -/
noncomputable def v19688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 28 ⟨7, 7159, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19689. -/
noncomputable def v19689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 29 ⟨7, 7159, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19690. -/
noncomputable def v19690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 30 ⟨7, 7159, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19691. -/
noncomputable def v19691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 31 ⟨7, 7159, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19692. -/
noncomputable def v19692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 32 ⟨7, 7159, 4, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19693. -/
noncomputable def v19693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 33 ⟨7, 7159, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19694. -/
noncomputable def v19694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 34 ⟨7, 7159, 4, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19695. -/
noncomputable def v19695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 35 ⟨7, 7159, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19696. -/
noncomputable def v19696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 36 ⟨7, 7159, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19697. -/
noncomputable def v19697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 37 ⟨7, 7159, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19698. -/
noncomputable def v19698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 38 ⟨7, 7159, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19699. -/
noncomputable def v19699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 39 ⟨7, 7159, 5, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19700. -/
noncomputable def v19700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 40 ⟨7, 7159, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19701. -/
noncomputable def v19701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 41 ⟨7, 7159, 5, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19702. -/
noncomputable def v19702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 42 ⟨7, 7159, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19703. -/
noncomputable def v19703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 43 ⟨7, 7159, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19704. -/
noncomputable def v19704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 44 ⟨7, 7159, 5, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19705. -/
noncomputable def v19705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 45 ⟨7, 7159, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19706. -/
noncomputable def v19706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 46 ⟨7, 7159, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19707. -/
noncomputable def v19707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 47 ⟨7, 7159, 6, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19708. -/
noncomputable def v19708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 48 ⟨7, 7159, 6, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19709. -/
noncomputable def v19709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 49 ⟨7, 7159, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19710. -/
noncomputable def v19710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 50 ⟨7, 7159, 6, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19711. -/
noncomputable def v19711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 51 ⟨7, 7159, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19712. -/
noncomputable def v19712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 52 ⟨7, 7159, 7, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19713. -/
noncomputable def v19713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 53 ⟨7, 7159, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19714. -/
noncomputable def v19714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 54 ⟨7, 7159, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19715. -/
noncomputable def v19715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 55 ⟨7, 7159, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19716. -/
noncomputable def v19716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 56 ⟨7, 7159, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19717. -/
noncomputable def v19717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 57 ⟨7, 7159, 8, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19718. -/
noncomputable def v19718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 58 ⟨7, 7159, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19719. -/
noncomputable def v19719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 59 ⟨7, 7159, 8, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19720. -/
noncomputable def v19720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 60 ⟨7, 7159, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19721. -/
noncomputable def v19721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 61 ⟨7, 7159, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19722. -/
noncomputable def v19722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 62 ⟨7, 7159, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19723. -/
noncomputable def v19723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 63 ⟨7, 7159, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19724. -/
noncomputable def v19724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 64 ⟨7, 7159, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19725. -/
noncomputable def v19725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7159 group7_7159_valid 65 ⟨7, 7159, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7164. -/
noncomputable def group7Mask7164 : List PatternKey := [⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7164, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7164, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7164, 2,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7164, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7164, 2, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7164, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7164, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7164, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7164, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7164, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7164, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7164,
    4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7164, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7164, 4, 9, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7164, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7164, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7164, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7164, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7164, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7164, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7164,
    6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7164, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7164, 6, 9, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7164, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7164, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7164, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7164, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7164, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7164, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7164, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7164, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7164, 11,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7164, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7164_valid : ∀ k ∈ group7Mask7164, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7164 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 19726. -/
noncomputable def v19726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 0 ⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19727. -/
noncomputable def v19727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 1 ⟨7, 7164, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19728. -/
noncomputable def v19728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 2 ⟨7, 7164, 2, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19729. -/
noncomputable def v19729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 3 ⟨7, 7164, 2, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19730. -/
noncomputable def v19730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 4 ⟨7, 7164, 2, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19731. -/
noncomputable def v19731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 5 ⟨7, 7164, 2, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19732. -/
noncomputable def v19732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 6 ⟨7, 7164, 2, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19733. -/
noncomputable def v19733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 7 ⟨7, 7164, 2, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19734. -/
noncomputable def v19734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 8 ⟨7, 7164, 2, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19735. -/
noncomputable def v19735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 9 ⟨7, 7164, 2, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19736. -/
noncomputable def v19736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 10 ⟨7, 7164, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19737. -/
noncomputable def v19737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 11 ⟨7, 7164, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19738. -/
noncomputable def v19738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 12 ⟨7, 7164, 4, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19739. -/
noncomputable def v19739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 13 ⟨7, 7164, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19740. -/
noncomputable def v19740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 14 ⟨7, 7164, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19741. -/
noncomputable def v19741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 15 ⟨7, 7164, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19742. -/
noncomputable def v19742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 16 ⟨7, 7164, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19743. -/
noncomputable def v19743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 17 ⟨7, 7164, 5, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19744. -/
noncomputable def v19744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 18 ⟨7, 7164, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19745. -/
noncomputable def v19745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 19 ⟨7, 7164, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19746. -/
noncomputable def v19746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 20 ⟨7, 7164, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19747. -/
noncomputable def v19747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 21 ⟨7, 7164, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19748. -/
noncomputable def v19748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 22 ⟨7, 7164, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19749. -/
noncomputable def v19749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 23 ⟨7, 7164, 6, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19750. -/
noncomputable def v19750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 24 ⟨7, 7164, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19751. -/
noncomputable def v19751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 25 ⟨7, 7164, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19752. -/
noncomputable def v19752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 26 ⟨7, 7164, 7, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19753. -/
noncomputable def v19753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 27 ⟨7, 7164, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19754. -/
noncomputable def v19754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 28 ⟨7, 7164, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19755. -/
noncomputable def v19755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 29 ⟨7, 7164, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19756. -/
noncomputable def v19756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 30 ⟨7, 7164, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19757. -/
noncomputable def v19757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 31 ⟨7, 7164, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19758. -/
noncomputable def v19758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 32 ⟨7, 7164, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19759. -/
noncomputable def v19759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7164 group7_7164_valid 33 ⟨7, 7164, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7165. -/
noncomputable def group7Mask7165 : List PatternKey := [⟨7, 7165, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7165, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 0,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 0, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7165, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7165, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7165, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165,
    2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 2, 8, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7165, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 4, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 7165, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7165, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 4,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 5, 6, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7165, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 6, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 7165, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7165, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 7,
    8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 7, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7165, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 11, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 7165, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7165_valid : ∀ k ∈ group7Mask7165, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7165 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 19760. -/
noncomputable def v19760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 0 ⟨7, 7165, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19761. -/
noncomputable def v19761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 1 ⟨7, 7165, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19762. -/
noncomputable def v19762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 2 ⟨7, 7165, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19763. -/
noncomputable def v19763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 3 ⟨7, 7165, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19764. -/
noncomputable def v19764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 4 ⟨7, 7165, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19765. -/
noncomputable def v19765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 5 ⟨7, 7165, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19766. -/
noncomputable def v19766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 6 ⟨7, 7165, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19767. -/
noncomputable def v19767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 7 ⟨7, 7165, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19768. -/
noncomputable def v19768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 8 ⟨7, 7165, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19769. -/
noncomputable def v19769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 9 ⟨7, 7165, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19770. -/
noncomputable def v19770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 10 ⟨7, 7165, 2, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19771. -/
noncomputable def v19771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 11 ⟨7, 7165, 2, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19772. -/
noncomputable def v19772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 12 ⟨7, 7165, 2, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19773. -/
noncomputable def v19773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 13 ⟨7, 7165, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19774. -/
noncomputable def v19774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 14 ⟨7, 7165, 2, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19775. -/
noncomputable def v19775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 15 ⟨7, 7165, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19776. -/
noncomputable def v19776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 16 ⟨7, 7165, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19777. -/
noncomputable def v19777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 17 ⟨7, 7165, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19778. -/
noncomputable def v19778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 18 ⟨7, 7165, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19779. -/
noncomputable def v19779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 19 ⟨7, 7165, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19780. -/
noncomputable def v19780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 20 ⟨7, 7165, 4, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19781. -/
noncomputable def v19781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 21 ⟨7, 7165, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19782. -/
noncomputable def v19782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 22 ⟨7, 7165, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19783. -/
noncomputable def v19783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 23 ⟨7, 7165, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19784. -/
noncomputable def v19784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 24 ⟨7, 7165, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19785. -/
noncomputable def v19785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 25 ⟨7, 7165, 5, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19786. -/
noncomputable def v19786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 26 ⟨7, 7165, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19787. -/
noncomputable def v19787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 27 ⟨7, 7165, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19788. -/
noncomputable def v19788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 28 ⟨7, 7165, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19789. -/
noncomputable def v19789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 29 ⟨7, 7165, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19790. -/
noncomputable def v19790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 30 ⟨7, 7165, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19791. -/
noncomputable def v19791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 31 ⟨7, 7165, 6, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19792. -/
noncomputable def v19792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 32 ⟨7, 7165, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19793. -/
noncomputable def v19793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 33 ⟨7, 7165, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19794. -/
noncomputable def v19794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 34 ⟨7, 7165, 7, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19795. -/
noncomputable def v19795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 35 ⟨7, 7165, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19796. -/
noncomputable def v19796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 36 ⟨7, 7165, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19797. -/
noncomputable def v19797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 37 ⟨7, 7165, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19798. -/
noncomputable def v19798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 38 ⟨7, 7165, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19799. -/
noncomputable def v19799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 39 ⟨7, 7165, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19800. -/
noncomputable def v19800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 40 ⟨7, 7165, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19801. -/
noncomputable def v19801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7165 group7_7165_valid 41 ⟨7, 7165, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7166. -/
noncomputable def group7Mask7166 : List PatternKey := [⟨7, 7166, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7166, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 1,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 1, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7166, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7166, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7166, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166,
    2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 2, 8, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7166, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 4, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 7166, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7166, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 4,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 5, 6, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7166, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 6, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 7166, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7166, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 7,
    8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 7, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7166, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 11, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 7166, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7166_valid : ∀ k ∈ group7Mask7166, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7166 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 19802. -/
noncomputable def v19802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 0 ⟨7, 7166, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19803. -/
noncomputable def v19803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 1 ⟨7, 7166, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19804. -/
noncomputable def v19804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 2 ⟨7, 7166, 1, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19805. -/
noncomputable def v19805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 3 ⟨7, 7166, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19806. -/
noncomputable def v19806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 4 ⟨7, 7166, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19807. -/
noncomputable def v19807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 5 ⟨7, 7166, 1, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19808. -/
noncomputable def v19808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 6 ⟨7, 7166, 1, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19809. -/
noncomputable def v19809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 7 ⟨7, 7166, 1, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19810. -/
noncomputable def v19810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 8 ⟨7, 7166, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19811. -/
noncomputable def v19811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 9 ⟨7, 7166, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19812. -/
noncomputable def v19812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 10 ⟨7, 7166, 2, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19813. -/
noncomputable def v19813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 11 ⟨7, 7166, 2, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19814. -/
noncomputable def v19814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 12 ⟨7, 7166, 2, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19815. -/
noncomputable def v19815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 13 ⟨7, 7166, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19816. -/
noncomputable def v19816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 14 ⟨7, 7166, 2, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19817. -/
noncomputable def v19817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 15 ⟨7, 7166, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19818. -/
noncomputable def v19818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 16 ⟨7, 7166, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19819. -/
noncomputable def v19819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 17 ⟨7, 7166, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19820. -/
noncomputable def v19820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 18 ⟨7, 7166, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19821. -/
noncomputable def v19821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 19 ⟨7, 7166, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19822. -/
noncomputable def v19822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 20 ⟨7, 7166, 4, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19823. -/
noncomputable def v19823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 21 ⟨7, 7166, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19824. -/
noncomputable def v19824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 22 ⟨7, 7166, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19825. -/
noncomputable def v19825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 23 ⟨7, 7166, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19826. -/
noncomputable def v19826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 24 ⟨7, 7166, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19827. -/
noncomputable def v19827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 25 ⟨7, 7166, 5, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19828. -/
noncomputable def v19828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 26 ⟨7, 7166, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19829. -/
noncomputable def v19829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 27 ⟨7, 7166, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19830. -/
noncomputable def v19830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 28 ⟨7, 7166, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19831. -/
noncomputable def v19831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 29 ⟨7, 7166, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19832. -/
noncomputable def v19832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 30 ⟨7, 7166, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19833. -/
noncomputable def v19833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 31 ⟨7, 7166, 6, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19834. -/
noncomputable def v19834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 32 ⟨7, 7166, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19835. -/
noncomputable def v19835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 33 ⟨7, 7166, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19836. -/
noncomputable def v19836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 34 ⟨7, 7166, 7, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19837. -/
noncomputable def v19837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 35 ⟨7, 7166, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19838. -/
noncomputable def v19838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 36 ⟨7, 7166, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19839. -/
noncomputable def v19839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 37 ⟨7, 7166, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19840. -/
noncomputable def v19840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 38 ⟨7, 7166, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19841. -/
noncomputable def v19841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 39 ⟨7, 7166, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19842. -/
noncomputable def v19842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 40 ⟨7, 7166, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19843. -/
noncomputable def v19843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7166 group7_7166_valid 41 ⟨7, 7166, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7167. -/
noncomputable def group7Mask7167 : List PatternKey := [⟨7, 7167, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7167, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 0,
    4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 0, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7167, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7167, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7167, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167,
    1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 1, 7, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7167, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7167, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167,
    2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 2, 8, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7167, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 4, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 7167, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7167, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 4,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 5, 6, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7167, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 6, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 7167, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7167, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 7,
    8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 7, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7167, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 11, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 7167, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7167_valid : ∀ k ∈ group7Mask7167, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7167 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 19844. -/
noncomputable def v19844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 0 ⟨7, 7167, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19845. -/
noncomputable def v19845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 1 ⟨7, 7167, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19846. -/
noncomputable def v19846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 2 ⟨7, 7167, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19847. -/
noncomputable def v19847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 3 ⟨7, 7167, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19848. -/
noncomputable def v19848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 4 ⟨7, 7167, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19849. -/
noncomputable def v19849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 5 ⟨7, 7167, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19850. -/
noncomputable def v19850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 6 ⟨7, 7167, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19851. -/
noncomputable def v19851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 7 ⟨7, 7167, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19852. -/
noncomputable def v19852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 8 ⟨7, 7167, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19853. -/
noncomputable def v19853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 9 ⟨7, 7167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19854. -/
noncomputable def v19854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 10 ⟨7, 7167, 1, 2, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19855. -/
noncomputable def v19855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 11 ⟨7, 7167, 1, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19856. -/
noncomputable def v19856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 12 ⟨7, 7167, 1, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19857. -/
noncomputable def v19857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 13 ⟨7, 7167, 1, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19858. -/
noncomputable def v19858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 14 ⟨7, 7167, 1, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19859. -/
noncomputable def v19859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 15 ⟨7, 7167, 1, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19860. -/
noncomputable def v19860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 16 ⟨7, 7167, 1, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19861. -/
noncomputable def v19861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 17 ⟨7, 7167, 2, 2, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19862. -/
noncomputable def v19862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 18 ⟨7, 7167, 2, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19863. -/
noncomputable def v19863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 19 ⟨7, 7167, 2, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19864. -/
noncomputable def v19864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 20 ⟨7, 7167, 2, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19865. -/
noncomputable def v19865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 21 ⟨7, 7167, 2, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19866. -/
noncomputable def v19866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 22 ⟨7, 7167, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19867. -/
noncomputable def v19867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 23 ⟨7, 7167, 2, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19868. -/
noncomputable def v19868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 24 ⟨7, 7167, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19869. -/
noncomputable def v19869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 25 ⟨7, 7167, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19870. -/
noncomputable def v19870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 26 ⟨7, 7167, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19871. -/
noncomputable def v19871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 27 ⟨7, 7167, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19872. -/
noncomputable def v19872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 28 ⟨7, 7167, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19873. -/
noncomputable def v19873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 29 ⟨7, 7167, 4, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19874. -/
noncomputable def v19874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 30 ⟨7, 7167, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19875. -/
noncomputable def v19875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 31 ⟨7, 7167, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19876. -/
noncomputable def v19876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 32 ⟨7, 7167, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19877. -/
noncomputable def v19877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 33 ⟨7, 7167, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19878. -/
noncomputable def v19878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 34 ⟨7, 7167, 5, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19879. -/
noncomputable def v19879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 35 ⟨7, 7167, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19880. -/
noncomputable def v19880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 36 ⟨7, 7167, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19881. -/
noncomputable def v19881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 37 ⟨7, 7167, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19882. -/
noncomputable def v19882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 38 ⟨7, 7167, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19883. -/
noncomputable def v19883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 39 ⟨7, 7167, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19884. -/
noncomputable def v19884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 40 ⟨7, 7167, 6, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19885. -/
noncomputable def v19885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 41 ⟨7, 7167, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19886. -/
noncomputable def v19886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 42 ⟨7, 7167, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19887. -/
noncomputable def v19887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 43 ⟨7, 7167, 7, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19888. -/
noncomputable def v19888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 44 ⟨7, 7167, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19889. -/
noncomputable def v19889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 45 ⟨7, 7167, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19890. -/
noncomputable def v19890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 46 ⟨7, 7167, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19891. -/
noncomputable def v19891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 47 ⟨7, 7167, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19892. -/
noncomputable def v19892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 48 ⟨7, 7167, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19893. -/
noncomputable def v19893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 49 ⟨7, 7167, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19894. -/
noncomputable def v19894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7167 group7_7167_valid 50 ⟨7, 7167, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7740. -/
noncomputable def group7Mask7740 : List PatternKey := [⟨7, 7740, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7740, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7740, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7740, 2,
    9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7740, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7740, 2, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7740, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7740, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7740, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7740_valid : ∀ k ∈ group7Mask7740, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7740 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 19895. -/
noncomputable def v19895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7740 group7_7740_valid 0 ⟨7, 7740, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19896. -/
noncomputable def v19896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7740 group7_7740_valid 1 ⟨7, 7740, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19897. -/
noncomputable def v19897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7740 group7_7740_valid 2 ⟨7, 7740, 2, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19898. -/
noncomputable def v19898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7740 group7_7740_valid 3 ⟨7, 7740, 2, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19899. -/
noncomputable def v19899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7740 group7_7740_valid 4 ⟨7, 7740, 2, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19900. -/
noncomputable def v19900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7740 group7_7740_valid 5 ⟨7, 7740, 2, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19901. -/
noncomputable def v19901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7740 group7_7740_valid 6 ⟨7, 7740, 9, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19902. -/
noncomputable def v19902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7740 group7_7740_valid 7 ⟨7, 7740, 9, 10, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19903. -/
noncomputable def v19903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7740 group7_7740_valid 8 ⟨7, 7740, 9, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7741. -/
noncomputable def group7Mask7741 : List PatternKey := [⟨7, 7741, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7741, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7741, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7741, 0,
    9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7741, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7741, 2, 2, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7741, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7741, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7741, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7741, 2, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 7741, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7741, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7741, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7741, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7741, 4,
    10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7741, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7741, 9, 9, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7741, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7741, 9, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7741, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7741, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩]
theorem group7_7741_valid : ∀ k ∈ group7Mask7741, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7741 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 19904. -/
noncomputable def v19904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7741 group7_7741_valid 0 ⟨7, 7741, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19905. -/
noncomputable def v19905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7741 group7_7741_valid 1 ⟨7, 7741, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19906. -/
noncomputable def v19906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7741 group7_7741_valid 2 ⟨7, 7741, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19907. -/
noncomputable def v19907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7741 group7_7741_valid 3 ⟨7, 7741, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19908. -/
noncomputable def v19908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7741 group7_7741_valid 4 ⟨7, 7741, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19909. -/
noncomputable def v19909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7741 group7_7741_valid 5 ⟨7, 7741, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19910. -/
noncomputable def v19910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7741 group7_7741_valid 6 ⟨7, 7741, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19911. -/
noncomputable def v19911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7741 group7_7741_valid 7 ⟨7, 7741, 2, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19912. -/
noncomputable def v19912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7741 group7_7741_valid 8 ⟨7, 7741, 2, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19913. -/
noncomputable def v19913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7741 group7_7741_valid 9 ⟨7, 7741, 2, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19914. -/
noncomputable def v19914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7741 group7_7741_valid 10 ⟨7, 7741, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19915. -/
noncomputable def v19915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7741 group7_7741_valid 11 ⟨7, 7741, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19916. -/
noncomputable def v19916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7741 group7_7741_valid 12 ⟨7, 7741, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19917. -/
noncomputable def v19917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7741 group7_7741_valid 13 ⟨7, 7741, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19918. -/
noncomputable def v19918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7741 group7_7741_valid 14 ⟨7, 7741, 4, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19919. -/
noncomputable def v19919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7741 group7_7741_valid 15 ⟨7, 7741, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19920. -/
noncomputable def v19920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7741 group7_7741_valid 16 ⟨7, 7741, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19921. -/
noncomputable def v19921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7741 group7_7741_valid 17 ⟨7, 7741, 9, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19922. -/
noncomputable def v19922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7741 group7_7741_valid 18 ⟨7, 7741, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19923. -/
noncomputable def v19923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7741 group7_7741_valid 19 ⟨7, 7741, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19924. -/
noncomputable def v19924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7741 group7_7741_valid 20 ⟨7, 7741, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7743. -/
noncomputable def group7Mask7743 : List PatternKey := [⟨7, 7743, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7743, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7743, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7743, 0,
    4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7743, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7743, 0, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7743, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7743, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7743, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7743, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7743, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7743, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7743, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7743, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7743, 9,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7743_valid : ∀ k ∈ group7Mask7743, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7743 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 19925. -/
noncomputable def v19925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7743 group7_7743_valid 0 ⟨7, 7743, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19926. -/
noncomputable def v19926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7743 group7_7743_valid 1 ⟨7, 7743, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19927. -/
noncomputable def v19927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7743 group7_7743_valid 2 ⟨7, 7743, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19928. -/
noncomputable def v19928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7743 group7_7743_valid 3 ⟨7, 7743, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19929. -/
noncomputable def v19929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7743 group7_7743_valid 4 ⟨7, 7743, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19930. -/
noncomputable def v19930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7743 group7_7743_valid 5 ⟨7, 7743, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19931. -/
noncomputable def v19931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7743 group7_7743_valid 6 ⟨7, 7743, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19932. -/
noncomputable def v19932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7743 group7_7743_valid 7 ⟨7, 7743, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19933. -/
noncomputable def v19933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7743 group7_7743_valid 8 ⟨7, 7743, 2, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19934. -/
noncomputable def v19934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7743 group7_7743_valid 9 ⟨7, 7743, 2, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19935. -/
noncomputable def v19935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7743 group7_7743_valid 10 ⟨7, 7743, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19936. -/
noncomputable def v19936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7743 group7_7743_valid 11 ⟨7, 7743, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19937. -/
noncomputable def v19937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7743 group7_7743_valid 12 ⟨7, 7743, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19938. -/
noncomputable def v19938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7743 group7_7743_valid 13 ⟨7, 7743, 9, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19939. -/
noncomputable def v19939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7743 group7_7743_valid 14 ⟨7, 7743, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7804. -/
noncomputable def group7Mask7804 : List PatternKey := [⟨7, 7804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7804, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7804, 2,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7804, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7804, 2, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7804, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7804, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7804, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7804, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7804, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7804, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7804_valid : ∀ k ∈ group7Mask7804, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7804 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 19940. -/
noncomputable def v19940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7804 group7_7804_valid 0 ⟨7, 7804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19941. -/
noncomputable def v19941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7804 group7_7804_valid 1 ⟨7, 7804, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19942. -/
noncomputable def v19942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7804 group7_7804_valid 2 ⟨7, 7804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19943. -/
noncomputable def v19943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7804 group7_7804_valid 3 ⟨7, 7804, 2, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19944. -/
noncomputable def v19944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7804 group7_7804_valid 4 ⟨7, 7804, 2, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19945. -/
noncomputable def v19945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7804 group7_7804_valid 5 ⟨7, 7804, 2, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19946. -/
noncomputable def v19946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7804 group7_7804_valid 6 ⟨7, 7804, 2, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19947. -/
noncomputable def v19947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7804 group7_7804_valid 7 ⟨7, 7804, 6, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19948. -/
noncomputable def v19948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7804 group7_7804_valid 8 ⟨7, 7804, 6, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19949. -/
noncomputable def v19949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7804 group7_7804_valid 9 ⟨7, 7804, 9, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19950. -/
noncomputable def v19950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7804 group7_7804_valid 10 ⟨7, 7804, 9, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19951. -/
noncomputable def v19951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7804 group7_7804_valid 11 ⟨7, 7804, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
end EN.Certificate.SharedKeys
