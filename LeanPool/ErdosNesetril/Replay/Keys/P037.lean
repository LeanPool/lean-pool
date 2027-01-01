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
/-- The canonical keys on 7 active vertices and adjacency mask 15868. -/
noncomputable def group7Mask15868 : List PatternKey := [⟨7, 15868, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 15868, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    15868, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15868, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15868,
    2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15868, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15868, 4, 4,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15868, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15868, 4, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 15868, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15868, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 15868, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15868, 4, 13, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 15868, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15868, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    15868, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15868,
    7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15868, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15868, 7, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15868, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15868, 7, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 15868, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15868, 10, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩]
theorem group7_15868_valid : ∀ k ∈ group7Mask15868, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (15868 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 21275. -/
noncomputable def v21275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15868 group7_15868_valid 0 ⟨7, 15868, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21276. -/
noncomputable def v21276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15868 group7_15868_valid 1 ⟨7, 15868, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21277. -/
noncomputable def v21277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15868 group7_15868_valid 2 ⟨7, 15868, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21278. -/
noncomputable def v21278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15868 group7_15868_valid 3 ⟨7, 15868, 2, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21279. -/
noncomputable def v21279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15868 group7_15868_valid 4 ⟨7, 15868, 2, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21280. -/
noncomputable def v21280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15868 group7_15868_valid 5 ⟨7, 15868, 2, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21281. -/
noncomputable def v21281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15868 group7_15868_valid 6 ⟨7, 15868, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21282. -/
noncomputable def v21282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15868 group7_15868_valid 7 ⟨7, 15868, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21283. -/
noncomputable def v21283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15868 group7_15868_valid 8 ⟨7, 15868, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21284. -/
noncomputable def v21284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15868 group7_15868_valid 9 ⟨7, 15868, 4, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21285. -/
noncomputable def v21285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15868 group7_15868_valid 10 ⟨7, 15868, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21286. -/
noncomputable def v21286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15868 group7_15868_valid 11 ⟨7, 15868, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21287. -/
noncomputable def v21287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15868 group7_15868_valid 12 ⟨7, 15868, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21288. -/
noncomputable def v21288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15868 group7_15868_valid 13 ⟨7, 15868, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21289. -/
noncomputable def v21289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15868 group7_15868_valid 14 ⟨7, 15868, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21290. -/
noncomputable def v21290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15868 group7_15868_valid 15 ⟨7, 15868, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21291. -/
noncomputable def v21291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15868 group7_15868_valid 16 ⟨7, 15868, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21292. -/
noncomputable def v21292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15868 group7_15868_valid 17 ⟨7, 15868, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21293. -/
noncomputable def v21293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15868 group7_15868_valid 18 ⟨7, 15868, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21294. -/
noncomputable def v21294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15868 group7_15868_valid 19 ⟨7, 15868, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21295. -/
noncomputable def v21295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15868 group7_15868_valid 20 ⟨7, 15868, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21296. -/
noncomputable def v21296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15868 group7_15868_valid 21 ⟨7, 15868, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21297. -/
noncomputable def v21297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15868 group7_15868_valid 22 ⟨7, 15868, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21298. -/
noncomputable def v21298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15868 group7_15868_valid 23 ⟨7, 15868, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21299. -/
noncomputable def v21299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15868 group7_15868_valid 24 ⟨7, 15868, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 15869. -/
noncomputable def group7Mask15869 : List PatternKey := [⟨7, 15869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 15869, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    15869, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869,
    0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 0, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 2, 2, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 15869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 15869, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 15869, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    15869, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869,
    2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 4, 4,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 4, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 15869, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 15869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 4, 13, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 15869, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    15869, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869,
    5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 6, 6,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 6, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 15869, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 6, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 15869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 7, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 15869, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    15869, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869,
    10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 10,
    13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 11, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 13, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩]
theorem group7_15869_valid : ∀ k ∈ group7Mask15869, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (15869 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 21300. -/
noncomputable def v21300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 0 ⟨7, 15869, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21301. -/
noncomputable def v21301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 1 ⟨7, 15869, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21302. -/
noncomputable def v21302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 2 ⟨7, 15869, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21303. -/
noncomputable def v21303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 3 ⟨7, 15869, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21304. -/
noncomputable def v21304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 4 ⟨7, 15869, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21305. -/
noncomputable def v21305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 5 ⟨7, 15869, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21306. -/
noncomputable def v21306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 6 ⟨7, 15869, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21307. -/
noncomputable def v21307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 7 ⟨7, 15869, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21308. -/
noncomputable def v21308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 8 ⟨7, 15869, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21309. -/
noncomputable def v21309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 9 ⟨7, 15869, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21310. -/
noncomputable def v21310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 10 ⟨7, 15869, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21311. -/
noncomputable def v21311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 11 ⟨7, 15869, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21312. -/
noncomputable def v21312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 12 ⟨7, 15869, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21313. -/
noncomputable def v21313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 13 ⟨7, 15869, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21314. -/
noncomputable def v21314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 14 ⟨7, 15869, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21315. -/
noncomputable def v21315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 15 ⟨7, 15869, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21316. -/
noncomputable def v21316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 16 ⟨7, 15869, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21317. -/
noncomputable def v21317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 17 ⟨7, 15869, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21318. -/
noncomputable def v21318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 18 ⟨7, 15869, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21319. -/
noncomputable def v21319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 19 ⟨7, 15869, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21320. -/
noncomputable def v21320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 20 ⟨7, 15869, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21321. -/
noncomputable def v21321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 21 ⟨7, 15869, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21322. -/
noncomputable def v21322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 22 ⟨7, 15869, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21323. -/
noncomputable def v21323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 23 ⟨7, 15869, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21324. -/
noncomputable def v21324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 24 ⟨7, 15869, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21325. -/
noncomputable def v21325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 25 ⟨7, 15869, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21326. -/
noncomputable def v21326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 26 ⟨7, 15869, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21327. -/
noncomputable def v21327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 27 ⟨7, 15869, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21328. -/
noncomputable def v21328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 28 ⟨7, 15869, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21329. -/
noncomputable def v21329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 29 ⟨7, 15869, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21330. -/
noncomputable def v21330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 30 ⟨7, 15869, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21331. -/
noncomputable def v21331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 31 ⟨7, 15869, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21332. -/
noncomputable def v21332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 32 ⟨7, 15869, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21333. -/
noncomputable def v21333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 33 ⟨7, 15869, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21334. -/
noncomputable def v21334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 34 ⟨7, 15869, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21335. -/
noncomputable def v21335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 35 ⟨7, 15869, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21336. -/
noncomputable def v21336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 36 ⟨7, 15869, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21337. -/
noncomputable def v21337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 37 ⟨7, 15869, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21338. -/
noncomputable def v21338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 38 ⟨7, 15869, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21339. -/
noncomputable def v21339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 39 ⟨7, 15869, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21340. -/
noncomputable def v21340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 40 ⟨7, 15869, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21341. -/
noncomputable def v21341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 41 ⟨7, 15869, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21342. -/
noncomputable def v21342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 42 ⟨7, 15869, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21343. -/
noncomputable def v21343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 43 ⟨7, 15869, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21344. -/
noncomputable def v21344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 44 ⟨7, 15869, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21345. -/
noncomputable def v21345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 45 ⟨7, 15869, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21346. -/
noncomputable def v21346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 46 ⟨7, 15869, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21347. -/
noncomputable def v21347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 47 ⟨7, 15869, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21348. -/
noncomputable def v21348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 48 ⟨7, 15869, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21349. -/
noncomputable def v21349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 49 ⟨7, 15869, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21350. -/
noncomputable def v21350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15869 group7_15869_valid 50 ⟨7, 15869, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 15871. -/
noncomputable def group7Mask15871 : List PatternKey := [⟨7, 15871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 15871, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    15871, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871,
    0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 0, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 0, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 15871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 2, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 15871, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    15871, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871,
    4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 4, 7, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 4, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 15871, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 15871, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 6, 10, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 15871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    15871, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871,
    7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 10,
    10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_15871_valid : ∀ k ∈ group7Mask15871, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (15871 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 21351. -/
noncomputable def v21351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 0 ⟨7, 15871, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21352. -/
noncomputable def v21352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 1 ⟨7, 15871, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21353. -/
noncomputable def v21353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 2 ⟨7, 15871, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21354. -/
noncomputable def v21354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 3 ⟨7, 15871, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21355. -/
noncomputable def v21355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 4 ⟨7, 15871, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21356. -/
noncomputable def v21356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 5 ⟨7, 15871, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21357. -/
noncomputable def v21357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 6 ⟨7, 15871, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21358. -/
noncomputable def v21358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 7 ⟨7, 15871, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21359. -/
noncomputable def v21359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 8 ⟨7, 15871, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21360. -/
noncomputable def v21360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 9 ⟨7, 15871, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21361. -/
noncomputable def v21361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 10 ⟨7, 15871, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21362. -/
noncomputable def v21362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 11 ⟨7, 15871, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21363. -/
noncomputable def v21363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 12 ⟨7, 15871, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21364. -/
noncomputable def v21364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 13 ⟨7, 15871, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21365. -/
noncomputable def v21365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 14 ⟨7, 15871, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21366. -/
noncomputable def v21366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 15 ⟨7, 15871, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21367. -/
noncomputable def v21367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 16 ⟨7, 15871, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21368. -/
noncomputable def v21368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 17 ⟨7, 15871, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21369. -/
noncomputable def v21369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 18 ⟨7, 15871, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21370. -/
noncomputable def v21370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 19 ⟨7, 15871, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21371. -/
noncomputable def v21371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 20 ⟨7, 15871, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21372. -/
noncomputable def v21372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 21 ⟨7, 15871, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21373. -/
noncomputable def v21373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 22 ⟨7, 15871, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21374. -/
noncomputable def v21374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 23 ⟨7, 15871, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21375. -/
noncomputable def v21375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 24 ⟨7, 15871, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21376. -/
noncomputable def v21376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 25 ⟨7, 15871, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21377. -/
noncomputable def v21377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 26 ⟨7, 15871, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21378. -/
noncomputable def v21378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 27 ⟨7, 15871, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21379. -/
noncomputable def v21379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 28 ⟨7, 15871, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21380. -/
noncomputable def v21380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 29 ⟨7, 15871, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21381. -/
noncomputable def v21381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 30 ⟨7, 15871, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21382. -/
noncomputable def v21382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 31 ⟨7, 15871, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21383. -/
noncomputable def v21383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 32 ⟨7, 15871, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21384. -/
noncomputable def v21384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 33 ⟨7, 15871, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21385. -/
noncomputable def v21385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask15871 group7_15871_valid 34 ⟨7, 15871, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 16316. -/
noncomputable def group7Mask16316 : List PatternKey := [⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16316, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    16316, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16316, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16316,
    2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16316, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16316, 2, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16316, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16316, 5, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 16316, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16316, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 16316, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_16316_valid : ∀ k ∈ group7Mask16316, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (16316 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 21386. -/
noncomputable def v21386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16316 group7_16316_valid 0 ⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21387. -/
noncomputable def v21387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16316 group7_16316_valid 1 ⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21388. -/
noncomputable def v21388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16316 group7_16316_valid 2 ⟨7, 16316, 2, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21389. -/
noncomputable def v21389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16316 group7_16316_valid 3 ⟨7, 16316, 2, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21390. -/
noncomputable def v21390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16316 group7_16316_valid 4 ⟨7, 16316, 2, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21391. -/
noncomputable def v21391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16316 group7_16316_valid 5 ⟨7, 16316, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21392. -/
noncomputable def v21392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16316 group7_16316_valid 6 ⟨7, 16316, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21393. -/
noncomputable def v21393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16316 group7_16316_valid 7 ⟨7, 16316, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21394. -/
noncomputable def v21394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16316 group7_16316_valid 8 ⟨7, 16316, 5, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21395. -/
noncomputable def v21395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16316 group7_16316_valid 9 ⟨7, 16316, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21396. -/
noncomputable def v21396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16316 group7_16316_valid 10 ⟨7, 16316, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21397. -/
noncomputable def v21397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16316 group7_16316_valid 11 ⟨7, 16316, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21398. -/
noncomputable def v21398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16316 group7_16316_valid 12 ⟨7, 16316, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 16317. -/
noncomputable def group7Mask16317 : List PatternKey := [⟨7, 16317, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 16317, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16317, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    16317, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16317, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16317,
    2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16317, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16317, 2, 7, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16317, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16317, 2, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 16317, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16317, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 16317, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16317, 5, 10, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 16317, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16317, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 16317, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_16317_valid : ∀ k ∈ group7Mask16317, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (16317 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 21399. -/
noncomputable def v21399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16317 group7_16317_valid 0 ⟨7, 16317, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21400. -/
noncomputable def v21400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16317 group7_16317_valid 1 ⟨7, 16317, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21401. -/
noncomputable def v21401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16317 group7_16317_valid 2 ⟨7, 16317, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21402. -/
noncomputable def v21402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16317 group7_16317_valid 3 ⟨7, 16317, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21403. -/
noncomputable def v21403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16317 group7_16317_valid 4 ⟨7, 16317, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21404. -/
noncomputable def v21404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16317 group7_16317_valid 5 ⟨7, 16317, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21405. -/
noncomputable def v21405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16317 group7_16317_valid 6 ⟨7, 16317, 2, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21406. -/
noncomputable def v21406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16317 group7_16317_valid 7 ⟨7, 16317, 2, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21407. -/
noncomputable def v21407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16317 group7_16317_valid 8 ⟨7, 16317, 2, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21408. -/
noncomputable def v21408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16317 group7_16317_valid 9 ⟨7, 16317, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21409. -/
noncomputable def v21409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16317 group7_16317_valid 10 ⟨7, 16317, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21410. -/
noncomputable def v21410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16317 group7_16317_valid 11 ⟨7, 16317, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21411. -/
noncomputable def v21411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16317 group7_16317_valid 12 ⟨7, 16317, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21412. -/
noncomputable def v21412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16317 group7_16317_valid 13 ⟨7, 16317, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21413. -/
noncomputable def v21413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16317 group7_16317_valid 14 ⟨7, 16317, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21414. -/
noncomputable def v21414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16317 group7_16317_valid 15 ⟨7, 16317, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21415. -/
noncomputable def v21415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16317 group7_16317_valid 16 ⟨7, 16317, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 16318. -/
noncomputable def group7Mask16318 : List PatternKey := [⟨7, 16318, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 16318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    16318, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318,
    1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 2, 3,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 2, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 16318, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 16318, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 16318, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    16318, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318,
    7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 7, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 7, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 10, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 11, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩]
theorem group7_16318_valid : ∀ k ∈ group7Mask16318, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (16318 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 21416. -/
noncomputable def v21416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16318 group7_16318_valid 0 ⟨7, 16318, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21417. -/
noncomputable def v21417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16318 group7_16318_valid 1 ⟨7, 16318, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21418. -/
noncomputable def v21418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16318 group7_16318_valid 2 ⟨7, 16318, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21419. -/
noncomputable def v21419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16318 group7_16318_valid 3 ⟨7, 16318, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21420. -/
noncomputable def v21420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16318 group7_16318_valid 4 ⟨7, 16318, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21421. -/
noncomputable def v21421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16318 group7_16318_valid 5 ⟨7, 16318, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21422. -/
noncomputable def v21422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16318 group7_16318_valid 6 ⟨7, 16318, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21423. -/
noncomputable def v21423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16318 group7_16318_valid 7 ⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21424. -/
noncomputable def v21424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16318 group7_16318_valid 8 ⟨7, 16318, 2, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21425. -/
noncomputable def v21425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16318 group7_16318_valid 9 ⟨7, 16318, 2, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21426. -/
noncomputable def v21426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16318 group7_16318_valid 10 ⟨7, 16318, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21427. -/
noncomputable def v21427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16318 group7_16318_valid 11 ⟨7, 16318, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21428. -/
noncomputable def v21428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16318 group7_16318_valid 12 ⟨7, 16318, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21429. -/
noncomputable def v21429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16318 group7_16318_valid 13 ⟨7, 16318, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21430. -/
noncomputable def v21430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16318 group7_16318_valid 14 ⟨7, 16318, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21431. -/
noncomputable def v21431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16318 group7_16318_valid 15 ⟨7, 16318, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21432. -/
noncomputable def v21432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16318 group7_16318_valid 16 ⟨7, 16318, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21433. -/
noncomputable def v21433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16318 group7_16318_valid 17 ⟨7, 16318, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21434. -/
noncomputable def v21434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16318 group7_16318_valid 18 ⟨7, 16318, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21435. -/
noncomputable def v21435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16318 group7_16318_valid 19 ⟨7, 16318, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21436. -/
noncomputable def v21436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16318 group7_16318_valid 20 ⟨7, 16318, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21437. -/
noncomputable def v21437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16318 group7_16318_valid 21 ⟨7, 16318, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21438. -/
noncomputable def v21438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16318 group7_16318_valid 22 ⟨7, 16318, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21439. -/
noncomputable def v21439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16318 group7_16318_valid 23 ⟨7, 16318, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21440. -/
noncomputable def v21440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16318 group7_16318_valid 24 ⟨7, 16318, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21441. -/
noncomputable def v21441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16318 group7_16318_valid 25 ⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21442. -/
noncomputable def v21442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16318 group7_16318_valid 26 ⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 16319. -/
noncomputable def group7Mask16319 : List PatternKey := [⟨7, 16319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 16319, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    16319, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319,
    0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 1, 1,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 1, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 16319, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 16319, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 2, 2, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 16319, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    16319, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319,
    2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 2, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 5, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 16319, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 16319, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 7, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 16319, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    16319, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    16319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    16319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_16319_valid : ∀ k ∈ group7Mask16319, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (16319 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 21443. -/
noncomputable def v21443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 0 ⟨7, 16319, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21444. -/
noncomputable def v21444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 1 ⟨7, 16319, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21445. -/
noncomputable def v21445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 2 ⟨7, 16319, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21446. -/
noncomputable def v21446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 3 ⟨7, 16319, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21447. -/
noncomputable def v21447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 4 ⟨7, 16319, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21448. -/
noncomputable def v21448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 5 ⟨7, 16319, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21449. -/
noncomputable def v21449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 6 ⟨7, 16319, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21450. -/
noncomputable def v21450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 7 ⟨7, 16319, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21451. -/
noncomputable def v21451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 8 ⟨7, 16319, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21452. -/
noncomputable def v21452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 9 ⟨7, 16319, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21453. -/
noncomputable def v21453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 10 ⟨7, 16319, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21454. -/
noncomputable def v21454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 11 ⟨7, 16319, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21455. -/
noncomputable def v21455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 12 ⟨7, 16319, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21456. -/
noncomputable def v21456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 13 ⟨7, 16319, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21457. -/
noncomputable def v21457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 14 ⟨7, 16319, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21458. -/
noncomputable def v21458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 15 ⟨7, 16319, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21459. -/
noncomputable def v21459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 16 ⟨7, 16319, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21460. -/
noncomputable def v21460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 17 ⟨7, 16319, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21461. -/
noncomputable def v21461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 18 ⟨7, 16319, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21462. -/
noncomputable def v21462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 19 ⟨7, 16319, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21463. -/
noncomputable def v21463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 20 ⟨7, 16319, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21464. -/
noncomputable def v21464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 21 ⟨7, 16319, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21465. -/
noncomputable def v21465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 22 ⟨7, 16319, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21466. -/
noncomputable def v21466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 23 ⟨7, 16319, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21467. -/
noncomputable def v21467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 24 ⟨7, 16319, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21468. -/
noncomputable def v21468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 25 ⟨7, 16319, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21469. -/
noncomputable def v21469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 26 ⟨7, 16319, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21470. -/
noncomputable def v21470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 27 ⟨7, 16319, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21471. -/
noncomputable def v21471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 28 ⟨7, 16319, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21472. -/
noncomputable def v21472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 29 ⟨7, 16319, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21473. -/
noncomputable def v21473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 30 ⟨7, 16319, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21474. -/
noncomputable def v21474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 31 ⟨7, 16319, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21475. -/
noncomputable def v21475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 32 ⟨7, 16319, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21476. -/
noncomputable def v21476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16319 group7_16319_valid 33 ⟨7, 16319, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 16382. -/
noncomputable def group7Mask16382 : List PatternKey := [⟨7, 16382, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 16382, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16382, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    16382, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16382, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16382,
    1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16382, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16382, 2, 2,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16382, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16382, 2, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 16382, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16382, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 16382, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16382, 2, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 16382, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16382, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    16382, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16382, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16382,
    11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16382, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_16382_valid : ∀ k ∈ group7Mask16382, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (16382 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 21477. -/
noncomputable def v21477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16382 group7_16382_valid 0 ⟨7, 16382, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21478. -/
noncomputable def v21478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16382 group7_16382_valid 1 ⟨7, 16382, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21479. -/
noncomputable def v21479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16382 group7_16382_valid 2 ⟨7, 16382, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21480. -/
noncomputable def v21480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16382 group7_16382_valid 3 ⟨7, 16382, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21481. -/
noncomputable def v21481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16382 group7_16382_valid 4 ⟨7, 16382, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21482. -/
noncomputable def v21482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16382 group7_16382_valid 5 ⟨7, 16382, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21483. -/
noncomputable def v21483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16382 group7_16382_valid 6 ⟨7, 16382, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21484. -/
noncomputable def v21484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16382 group7_16382_valid 7 ⟨7, 16382, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21485. -/
noncomputable def v21485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16382 group7_16382_valid 8 ⟨7, 16382, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21486. -/
noncomputable def v21486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16382 group7_16382_valid 9 ⟨7, 16382, 2, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21487. -/
noncomputable def v21487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16382 group7_16382_valid 10 ⟨7, 16382, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21488. -/
noncomputable def v21488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16382 group7_16382_valid 11 ⟨7, 16382, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21489. -/
noncomputable def v21489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16382 group7_16382_valid 12 ⟨7, 16382, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21490. -/
noncomputable def v21490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16382 group7_16382_valid 13 ⟨7, 16382, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21491. -/
noncomputable def v21491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16382 group7_16382_valid 14 ⟨7, 16382, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21492. -/
noncomputable def v21492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16382 group7_16382_valid 15 ⟨7, 16382, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21493. -/
noncomputable def v21493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16382 group7_16382_valid 16 ⟨7, 16382, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21494. -/
noncomputable def v21494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16382 group7_16382_valid 17 ⟨7, 16382, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21495. -/
noncomputable def v21495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16382 group7_16382_valid 18 ⟨7, 16382, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21496. -/
noncomputable def v21496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16382 group7_16382_valid 19 ⟨7, 16382, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 16383. -/
noncomputable def group7Mask16383 : List PatternKey := [⟨7, 16383, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 16383, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    16383, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383,
    1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 1, 5, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 1, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 16383, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 16383, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    16383, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383,
    2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 5, 5,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 5, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 11, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩]
theorem group7_16383_valid : ∀ k ∈ group7Mask16383, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (16383 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 21497. -/
noncomputable def v21497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16383 group7_16383_valid 0 ⟨7, 16383, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21498. -/
noncomputable def v21498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16383 group7_16383_valid 1 ⟨7, 16383, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21499. -/
noncomputable def v21499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16383 group7_16383_valid 2 ⟨7, 16383, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21500. -/
noncomputable def v21500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16383 group7_16383_valid 3 ⟨7, 16383, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21501. -/
noncomputable def v21501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16383 group7_16383_valid 4 ⟨7, 16383, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21502. -/
noncomputable def v21502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16383 group7_16383_valid 5 ⟨7, 16383, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21503. -/
noncomputable def v21503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16383 group7_16383_valid 6 ⟨7, 16383, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21504. -/
noncomputable def v21504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16383 group7_16383_valid 7 ⟨7, 16383, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21505. -/
noncomputable def v21505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16383 group7_16383_valid 8 ⟨7, 16383, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21506. -/
noncomputable def v21506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16383 group7_16383_valid 9 ⟨7, 16383, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21507. -/
noncomputable def v21507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16383 group7_16383_valid 10 ⟨7, 16383, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21508. -/
noncomputable def v21508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16383 group7_16383_valid 11 ⟨7, 16383, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21509. -/
noncomputable def v21509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16383 group7_16383_valid 12 ⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21510. -/
noncomputable def v21510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16383 group7_16383_valid 13 ⟨7, 16383, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21511. -/
noncomputable def v21511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16383 group7_16383_valid 14 ⟨7, 16383, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21512. -/
noncomputable def v21512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16383 group7_16383_valid 15 ⟨7, 16383, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21513. -/
noncomputable def v21513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16383 group7_16383_valid 16 ⟨7, 16383, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21514. -/
noncomputable def v21514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16383 group7_16383_valid 17 ⟨7, 16383, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21515. -/
noncomputable def v21515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16383 group7_16383_valid 18 ⟨7, 16383, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21516. -/
noncomputable def v21516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16383 group7_16383_valid 19 ⟨7, 16383, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21517. -/
noncomputable def v21517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16383 group7_16383_valid 20 ⟨7, 16383, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21518. -/
noncomputable def v21518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16383 group7_16383_valid 21 ⟨7, 16383, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21519. -/
noncomputable def v21519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16383 group7_16383_valid 22 ⟨7, 16383, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21520. -/
noncomputable def v21520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16383 group7_16383_valid 23 ⟨7, 16383, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21521. -/
noncomputable def v21521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask16383 group7_16383_valid 24 ⟨7, 16383, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 32700. -/
noncomputable def group7Mask32700 : List PatternKey := [⟨7, 32700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 32700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32700, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    32700, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_32700_valid : ∀ k ∈ group7Mask32700, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (32700 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 21522. -/
noncomputable def v21522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32700 group7_32700_valid 0 ⟨7, 32700, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21523. -/
noncomputable def v21523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32700 group7_32700_valid 1 ⟨7, 32700, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21524. -/
noncomputable def v21524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32700 group7_32700_valid 2 ⟨7, 32700, 2, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21525. -/
noncomputable def v21525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32700 group7_32700_valid 3 ⟨7, 32700, 2, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 32701. -/
noncomputable def group7Mask32701 : List PatternKey := [⟨7, 32701, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 32701, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32701, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    32701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32701,
    2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32701, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32701, 2, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32701, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32701, 11, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 32701, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_32701_valid : ∀ k ∈ group7Mask32701, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (32701 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 21526. -/
noncomputable def v21526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32701 group7_32701_valid 0 ⟨7, 32701, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21527. -/
noncomputable def v21527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32701 group7_32701_valid 1 ⟨7, 32701, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21528. -/
noncomputable def v21528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32701 group7_32701_valid 2 ⟨7, 32701, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21529. -/
noncomputable def v21529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32701 group7_32701_valid 3 ⟨7, 32701, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21530. -/
noncomputable def v21530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32701 group7_32701_valid 4 ⟨7, 32701, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21531. -/
noncomputable def v21531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32701 group7_32701_valid 5 ⟨7, 32701, 2, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21532. -/
noncomputable def v21532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32701 group7_32701_valid 6 ⟨7, 32701, 2, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21533. -/
noncomputable def v21533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32701 group7_32701_valid 7 ⟨7, 32701, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21534. -/
noncomputable def v21534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32701 group7_32701_valid 8 ⟨7, 32701, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21535. -/
noncomputable def v21535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32701 group7_32701_valid 9 ⟨7, 32701, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21536. -/
noncomputable def v21536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32701 group7_32701_valid 10 ⟨7, 32701, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 32703. -/
noncomputable def group7Mask32703 : List PatternKey := [⟨7, 32703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 32703, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32703, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    32703, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32703, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32703,
    2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32703, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32703, 2, 7, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32703, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32703, 7, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 32703, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32703, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 32703, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_32703_valid : ∀ k ∈ group7Mask32703, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (32703 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 21537. -/
noncomputable def v21537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32703 group7_32703_valid 0 ⟨7, 32703, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21538. -/
noncomputable def v21538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32703 group7_32703_valid 1 ⟨7, 32703, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21539. -/
noncomputable def v21539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32703 group7_32703_valid 2 ⟨7, 32703, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21540. -/
noncomputable def v21540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32703 group7_32703_valid 3 ⟨7, 32703, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21541. -/
noncomputable def v21541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32703 group7_32703_valid 4 ⟨7, 32703, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21542. -/
noncomputable def v21542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32703 group7_32703_valid 5 ⟨7, 32703, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21543. -/
noncomputable def v21543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32703 group7_32703_valid 6 ⟨7, 32703, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21544. -/
noncomputable def v21544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32703 group7_32703_valid 7 ⟨7, 32703, 2, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21545. -/
noncomputable def v21545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32703 group7_32703_valid 8 ⟨7, 32703, 2, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21546. -/
noncomputable def v21546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32703 group7_32703_valid 9 ⟨7, 32703, 7, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21547. -/
noncomputable def v21547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32703 group7_32703_valid 10 ⟨7, 32703, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21548. -/
noncomputable def v21548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32703 group7_32703_valid 11 ⟨7, 32703, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21549. -/
noncomputable def v21549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32703 group7_32703_valid 12 ⟨7, 32703, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 32767. -/
noncomputable def group7Mask32767 : List PatternKey := [⟨7, 32767, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 32767, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    32767, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32767,
    2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32767, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32767, 2, 8, #[
    0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_32767_valid : ∀ k ∈ group7Mask32767, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (32767 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 21550. -/
noncomputable def v21550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32767 group7_32767_valid 0 ⟨7, 32767, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21551. -/
noncomputable def v21551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32767 group7_32767_valid 1 ⟨7, 32767, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21552. -/
noncomputable def v21552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32767 group7_32767_valid 2 ⟨7, 32767, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21553. -/
noncomputable def v21553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32767 group7_32767_valid 3 ⟨7, 32767, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21554. -/
noncomputable def v21554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32767 group7_32767_valid 4 ⟨7, 32767, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21555. -/
noncomputable def v21555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32767 group7_32767_valid 5 ⟨7, 32767, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21556. -/
noncomputable def v21556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32767 group7_32767_valid 6 ⟨7, 32767, 2, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21557. -/
noncomputable def v21557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask32767 group7_32767_valid 7 ⟨7, 32767, 2, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 39409. -/
noncomputable def group7Mask39409 : List PatternKey := [⟨7, 39409, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 39409, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39409, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39409, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39409, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39409,
    4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39409, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39409, 4, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39409, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39409, 6, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39409, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39409, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 39409, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39409, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩]
theorem group7_39409_valid : ∀ k ∈ group7Mask39409, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (39409 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 21558. -/
noncomputable def v21558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39409 group7_39409_valid 0 ⟨7, 39409, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21559. -/
noncomputable def v21559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39409 group7_39409_valid 1 ⟨7, 39409, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21560. -/
noncomputable def v21560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39409 group7_39409_valid 2 ⟨7, 39409, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21561. -/
noncomputable def v21561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39409 group7_39409_valid 3 ⟨7, 39409, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21562. -/
noncomputable def v21562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39409 group7_39409_valid 4 ⟨7, 39409, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21563. -/
noncomputable def v21563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39409 group7_39409_valid 5 ⟨7, 39409, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21564. -/
noncomputable def v21564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39409 group7_39409_valid 6 ⟨7, 39409, 4, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21565. -/
noncomputable def v21565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39409 group7_39409_valid 7 ⟨7, 39409, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21566. -/
noncomputable def v21566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39409 group7_39409_valid 8 ⟨7, 39409, 6, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21567. -/
noncomputable def v21567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39409 group7_39409_valid 9 ⟨7, 39409, 6, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21568. -/
noncomputable def v21568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39409 group7_39409_valid 10 ⟨7, 39409, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21569. -/
noncomputable def v21569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39409 group7_39409_valid 11 ⟨7, 39409, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21570. -/
noncomputable def v21570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39409 group7_39409_valid 12 ⟨7, 39409, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21571. -/
noncomputable def v21571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39409 group7_39409_valid 13 ⟨7, 39409, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 39411. -/
noncomputable def group7Mask39411 : List PatternKey := [⟨7, 39411, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 39411, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39411, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39411, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39411, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39411,
    0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39411, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39411, 4, 4,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39411, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39411, 4, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39411, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39411, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 39411, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39411, 6, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 39411, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39411, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39411, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39411, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39411,
    7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39411, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39411, 15,
    15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_39411_valid : ∀ k ∈ group7Mask39411, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (39411 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 21572. -/
noncomputable def v21572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39411 group7_39411_valid 0 ⟨7, 39411, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21573. -/
noncomputable def v21573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39411 group7_39411_valid 1 ⟨7, 39411, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21574. -/
noncomputable def v21574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39411 group7_39411_valid 2 ⟨7, 39411, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21575. -/
noncomputable def v21575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39411 group7_39411_valid 3 ⟨7, 39411, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21576. -/
noncomputable def v21576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39411 group7_39411_valid 4 ⟨7, 39411, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21577. -/
noncomputable def v21577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39411 group7_39411_valid 5 ⟨7, 39411, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21578. -/
noncomputable def v21578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39411 group7_39411_valid 6 ⟨7, 39411, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21579. -/
noncomputable def v21579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39411 group7_39411_valid 7 ⟨7, 39411, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21580. -/
noncomputable def v21580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39411 group7_39411_valid 8 ⟨7, 39411, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21581. -/
noncomputable def v21581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39411 group7_39411_valid 9 ⟨7, 39411, 4, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21582. -/
noncomputable def v21582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39411 group7_39411_valid 10 ⟨7, 39411, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21583. -/
noncomputable def v21583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39411 group7_39411_valid 11 ⟨7, 39411, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21584. -/
noncomputable def v21584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39411 group7_39411_valid 12 ⟨7, 39411, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21585. -/
noncomputable def v21585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39411 group7_39411_valid 13 ⟨7, 39411, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21586. -/
noncomputable def v21586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39411 group7_39411_valid 14 ⟨7, 39411, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21587. -/
noncomputable def v21587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39411 group7_39411_valid 15 ⟨7, 39411, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21588. -/
noncomputable def v21588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39411 group7_39411_valid 16 ⟨7, 39411, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21589. -/
noncomputable def v21589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39411 group7_39411_valid 17 ⟨7, 39411, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21590. -/
noncomputable def v21590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39411 group7_39411_valid 18 ⟨7, 39411, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21591. -/
noncomputable def v21591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39411 group7_39411_valid 19 ⟨7, 39411, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21592. -/
noncomputable def v21592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39411 group7_39411_valid 20 ⟨7, 39411, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 39415. -/
noncomputable def group7Mask39415 : List PatternKey := [⟨7, 39415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 39415, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39415, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39415, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39415, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39415,
    0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39415, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39415, 4, 4,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39415, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39415, 4, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39415, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39415, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 39415, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39415, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 39415, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39415, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39415, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_39415_valid : ∀ k ∈ group7Mask39415, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (39415 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 21593. -/
noncomputable def v21593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39415 group7_39415_valid 0 ⟨7, 39415, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21594. -/
noncomputable def v21594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39415 group7_39415_valid 1 ⟨7, 39415, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21595. -/
noncomputable def v21595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39415 group7_39415_valid 2 ⟨7, 39415, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21596. -/
noncomputable def v21596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39415 group7_39415_valid 3 ⟨7, 39415, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21597. -/
noncomputable def v21597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39415 group7_39415_valid 4 ⟨7, 39415, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21598. -/
noncomputable def v21598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39415 group7_39415_valid 5 ⟨7, 39415, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21599. -/
noncomputable def v21599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39415 group7_39415_valid 6 ⟨7, 39415, 0, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21600. -/
noncomputable def v21600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39415 group7_39415_valid 7 ⟨7, 39415, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21601. -/
noncomputable def v21601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39415 group7_39415_valid 8 ⟨7, 39415, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21602. -/
noncomputable def v21602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39415 group7_39415_valid 9 ⟨7, 39415, 4, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21603. -/
noncomputable def v21603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39415 group7_39415_valid 10 ⟨7, 39415, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21604. -/
noncomputable def v21604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39415 group7_39415_valid 11 ⟨7, 39415, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21605. -/
noncomputable def v21605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39415 group7_39415_valid 12 ⟨7, 39415, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21606. -/
noncomputable def v21606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39415 group7_39415_valid 13 ⟨7, 39415, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21607. -/
noncomputable def v21607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39415 group7_39415_valid 14 ⟨7, 39415, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21608. -/
noncomputable def v21608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39415 group7_39415_valid 15 ⟨7, 39415, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21609. -/
noncomputable def v21609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39415 group7_39415_valid 16 ⟨7, 39415, 8, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 39423. -/
noncomputable def group7Mask39423 : List PatternKey := [⟨7, 39423, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 39423, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39423, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39423, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39423, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39423,
    4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39423, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39423, 4, 6, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39423, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39423, 6, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 39423, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_39423_valid : ∀ k ∈ group7Mask39423, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (39423 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 21610. -/
noncomputable def v21610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39423 group7_39423_valid 0 ⟨7, 39423, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21611. -/
noncomputable def v21611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39423 group7_39423_valid 1 ⟨7, 39423, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21612. -/
noncomputable def v21612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39423 group7_39423_valid 2 ⟨7, 39423, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21613. -/
noncomputable def v21613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39423 group7_39423_valid 3 ⟨7, 39423, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21614. -/
noncomputable def v21614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39423 group7_39423_valid 4 ⟨7, 39423, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21615. -/
noncomputable def v21615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39423 group7_39423_valid 5 ⟨7, 39423, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21616. -/
noncomputable def v21616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39423 group7_39423_valid 6 ⟨7, 39423, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21617. -/
noncomputable def v21617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39423 group7_39423_valid 7 ⟨7, 39423, 4, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21618. -/
noncomputable def v21618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39423 group7_39423_valid 8 ⟨7, 39423, 6, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21619. -/
noncomputable def v21619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39423 group7_39423_valid 9 ⟨7, 39423, 6, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21620. -/
noncomputable def v21620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39423 group7_39423_valid 10 ⟨7, 39423, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 39459. -/
noncomputable def group7Mask39459 : List PatternKey := [⟨7, 39459, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 39459, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39459, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39459, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39459, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39459,
    0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39459, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39459, 1, 5,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39459, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39459, 1, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39459, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39459, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 39459, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39459, 5, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 39459, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39459, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39459, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39459, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39459,
    11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39459, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39459, 11,
    15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39459, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_39459_valid : ∀ k ∈ group7Mask39459, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (39459 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 21621. -/
noncomputable def v21621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39459 group7_39459_valid 0 ⟨7, 39459, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21622. -/
noncomputable def v21622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39459 group7_39459_valid 1 ⟨7, 39459, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21623. -/
noncomputable def v21623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39459 group7_39459_valid 2 ⟨7, 39459, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21624. -/
noncomputable def v21624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39459 group7_39459_valid 3 ⟨7, 39459, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21625. -/
noncomputable def v21625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39459 group7_39459_valid 4 ⟨7, 39459, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21626. -/
noncomputable def v21626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39459 group7_39459_valid 5 ⟨7, 39459, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21627. -/
noncomputable def v21627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39459 group7_39459_valid 6 ⟨7, 39459, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21628. -/
noncomputable def v21628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39459 group7_39459_valid 7 ⟨7, 39459, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21629. -/
noncomputable def v21629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39459 group7_39459_valid 8 ⟨7, 39459, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21630. -/
noncomputable def v21630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39459 group7_39459_valid 9 ⟨7, 39459, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21631. -/
noncomputable def v21631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39459 group7_39459_valid 10 ⟨7, 39459, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21632. -/
noncomputable def v21632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39459 group7_39459_valid 11 ⟨7, 39459, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21633. -/
noncomputable def v21633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39459 group7_39459_valid 12 ⟨7, 39459, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21634. -/
noncomputable def v21634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39459 group7_39459_valid 13 ⟨7, 39459, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21635. -/
noncomputable def v21635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39459 group7_39459_valid 14 ⟨7, 39459, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21636. -/
noncomputable def v21636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39459 group7_39459_valid 15 ⟨7, 39459, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21637. -/
noncomputable def v21637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39459 group7_39459_valid 16 ⟨7, 39459, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21638. -/
noncomputable def v21638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39459 group7_39459_valid 17 ⟨7, 39459, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21639. -/
noncomputable def v21639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39459 group7_39459_valid 18 ⟨7, 39459, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21640. -/
noncomputable def v21640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39459 group7_39459_valid 19 ⟨7, 39459, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21641. -/
noncomputable def v21641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39459 group7_39459_valid 20 ⟨7, 39459, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21642. -/
noncomputable def v21642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39459 group7_39459_valid 21 ⟨7, 39459, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 39463. -/
noncomputable def group7Mask39463 : List PatternKey := [⟨7, 39463, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 39463, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39463, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39463, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39463, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39463,
    0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39463, 1, 2,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39463, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39463, 1, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39463, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39463, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 39463, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39463, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 39463, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39463, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39463, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39463, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39463,
    9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39463, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39463, 11,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39463, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39463, 12, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39463, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_39463_valid : ∀ k ∈ group7Mask39463, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (39463 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 21643. -/
noncomputable def v21643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39463 group7_39463_valid 0 ⟨7, 39463, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21644. -/
noncomputable def v21644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39463 group7_39463_valid 1 ⟨7, 39463, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21645. -/
noncomputable def v21645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39463 group7_39463_valid 2 ⟨7, 39463, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21646. -/
noncomputable def v21646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39463 group7_39463_valid 3 ⟨7, 39463, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21647. -/
noncomputable def v21647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39463 group7_39463_valid 4 ⟨7, 39463, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21648. -/
noncomputable def v21648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39463 group7_39463_valid 5 ⟨7, 39463, 0, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21649. -/
noncomputable def v21649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39463 group7_39463_valid 6 ⟨7, 39463, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21650. -/
noncomputable def v21650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39463 group7_39463_valid 7 ⟨7, 39463, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21651. -/
noncomputable def v21651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39463 group7_39463_valid 8 ⟨7, 39463, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21652. -/
noncomputable def v21652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39463 group7_39463_valid 9 ⟨7, 39463, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21653. -/
noncomputable def v21653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39463 group7_39463_valid 10 ⟨7, 39463, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21654. -/
noncomputable def v21654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39463 group7_39463_valid 11 ⟨7, 39463, 1, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21655. -/
noncomputable def v21655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39463 group7_39463_valid 12 ⟨7, 39463, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21656. -/
noncomputable def v21656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39463 group7_39463_valid 13 ⟨7, 39463, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21657. -/
noncomputable def v21657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39463 group7_39463_valid 14 ⟨7, 39463, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21658. -/
noncomputable def v21658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39463 group7_39463_valid 15 ⟨7, 39463, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21659. -/
noncomputable def v21659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39463 group7_39463_valid 16 ⟨7, 39463, 5, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21660. -/
noncomputable def v21660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39463 group7_39463_valid 17 ⟨7, 39463, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21661. -/
noncomputable def v21661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39463 group7_39463_valid 18 ⟨7, 39463, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21662. -/
noncomputable def v21662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39463 group7_39463_valid 19 ⟨7, 39463, 9, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21663. -/
noncomputable def v21663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39463 group7_39463_valid 20 ⟨7, 39463, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21664. -/
noncomputable def v21664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39463 group7_39463_valid 21 ⟨7, 39463, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21665. -/
noncomputable def v21665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39463 group7_39463_valid 22 ⟨7, 39463, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21666. -/
noncomputable def v21666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39463 group7_39463_valid 23 ⟨7, 39463, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 39471. -/
noncomputable def group7Mask39471 : List PatternKey := [⟨7, 39471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 39471, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39471, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39471, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39471, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39471,
    1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39471, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39471, 1, 5, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39471, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39471, 1, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39471, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39471, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 39471, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39471, 5, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 39471, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39471, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39471, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39471, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_39471_valid : ∀ k ∈ group7Mask39471, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (39471 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 21667. -/
noncomputable def v21667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39471 group7_39471_valid 0 ⟨7, 39471, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21668. -/
noncomputable def v21668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39471 group7_39471_valid 1 ⟨7, 39471, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21669. -/
noncomputable def v21669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39471 group7_39471_valid 2 ⟨7, 39471, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21670. -/
noncomputable def v21670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39471 group7_39471_valid 3 ⟨7, 39471, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21671. -/
noncomputable def v21671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39471 group7_39471_valid 4 ⟨7, 39471, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21672. -/
noncomputable def v21672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39471 group7_39471_valid 5 ⟨7, 39471, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21673. -/
noncomputable def v21673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39471 group7_39471_valid 6 ⟨7, 39471, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21674. -/
noncomputable def v21674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39471 group7_39471_valid 7 ⟨7, 39471, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21675. -/
noncomputable def v21675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39471 group7_39471_valid 8 ⟨7, 39471, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21676. -/
noncomputable def v21676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39471 group7_39471_valid 9 ⟨7, 39471, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21677. -/
noncomputable def v21677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39471 group7_39471_valid 10 ⟨7, 39471, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21678. -/
noncomputable def v21678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39471 group7_39471_valid 11 ⟨7, 39471, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21679. -/
noncomputable def v21679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39471 group7_39471_valid 12 ⟨7, 39471, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21680. -/
noncomputable def v21680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39471 group7_39471_valid 13 ⟨7, 39471, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21681. -/
noncomputable def v21681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39471 group7_39471_valid 14 ⟨7, 39471, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21682. -/
noncomputable def v21682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39471 group7_39471_valid 15 ⟨7, 39471, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21683. -/
noncomputable def v21683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39471 group7_39471_valid 16 ⟨7, 39471, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21684. -/
noncomputable def v21684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39471 group7_39471_valid 17 ⟨7, 39471, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 39475. -/
noncomputable def group7Mask39475 : List PatternKey := [⟨7, 39475, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 39475, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39475, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39475, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39475, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39475,
    0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39475, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39475, 1, 1,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39475, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39475, 1, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39475, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39475, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 39475, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39475, 5, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 39475, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39475, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39475, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39475, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39475,
    9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39475, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39475, 11,
    12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39475, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39475, 15, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_39475_valid : ∀ k ∈ group7Mask39475, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (39475 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 21685. -/
noncomputable def v21685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39475 group7_39475_valid 0 ⟨7, 39475, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21686. -/
noncomputable def v21686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39475 group7_39475_valid 1 ⟨7, 39475, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21687. -/
noncomputable def v21687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39475 group7_39475_valid 2 ⟨7, 39475, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21688. -/
noncomputable def v21688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39475 group7_39475_valid 3 ⟨7, 39475, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21689. -/
noncomputable def v21689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39475 group7_39475_valid 4 ⟨7, 39475, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21690. -/
noncomputable def v21690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39475 group7_39475_valid 5 ⟨7, 39475, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21691. -/
noncomputable def v21691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39475 group7_39475_valid 6 ⟨7, 39475, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21692. -/
noncomputable def v21692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39475 group7_39475_valid 7 ⟨7, 39475, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21693. -/
noncomputable def v21693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39475 group7_39475_valid 8 ⟨7, 39475, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21694. -/
noncomputable def v21694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39475 group7_39475_valid 9 ⟨7, 39475, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21695. -/
noncomputable def v21695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39475 group7_39475_valid 10 ⟨7, 39475, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21696. -/
noncomputable def v21696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39475 group7_39475_valid 11 ⟨7, 39475, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21697. -/
noncomputable def v21697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39475 group7_39475_valid 12 ⟨7, 39475, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21698. -/
noncomputable def v21698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39475 group7_39475_valid 13 ⟨7, 39475, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21699. -/
noncomputable def v21699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39475 group7_39475_valid 14 ⟨7, 39475, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21700. -/
noncomputable def v21700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39475 group7_39475_valid 15 ⟨7, 39475, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21701. -/
noncomputable def v21701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39475 group7_39475_valid 16 ⟨7, 39475, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21702. -/
noncomputable def v21702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39475 group7_39475_valid 17 ⟨7, 39475, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21703. -/
noncomputable def v21703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39475 group7_39475_valid 18 ⟨7, 39475, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21704. -/
noncomputable def v21704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39475 group7_39475_valid 19 ⟨7, 39475, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21705. -/
noncomputable def v21705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39475 group7_39475_valid 20 ⟨7, 39475, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21706. -/
noncomputable def v21706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39475 group7_39475_valid 21 ⟨7, 39475, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21707. -/
noncomputable def v21707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39475 group7_39475_valid 22 ⟨7, 39475, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 39479. -/
noncomputable def group7Mask39479 : List PatternKey := [⟨7, 39479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 39479, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39479, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39479, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39479, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39479,
    0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39479, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39479, 1, 1,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39479, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39479, 1, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39479, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39479, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 39479, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39479, 1, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 39479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39479, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39479, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39479, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39479,
    9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39479, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39479, 9, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39479, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39479, 11, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 39479, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39479, 12, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩]
theorem group7_39479_valid : ∀ k ∈ group7Mask39479, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (39479 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 21708. -/
noncomputable def v21708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39479 group7_39479_valid 0 ⟨7, 39479, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21709. -/
noncomputable def v21709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39479 group7_39479_valid 1 ⟨7, 39479, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21710. -/
noncomputable def v21710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39479 group7_39479_valid 2 ⟨7, 39479, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21711. -/
noncomputable def v21711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39479 group7_39479_valid 3 ⟨7, 39479, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21712. -/
noncomputable def v21712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39479 group7_39479_valid 4 ⟨7, 39479, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21713. -/
noncomputable def v21713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39479 group7_39479_valid 5 ⟨7, 39479, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21714. -/
noncomputable def v21714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39479 group7_39479_valid 6 ⟨7, 39479, 0, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21715. -/
noncomputable def v21715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39479 group7_39479_valid 7 ⟨7, 39479, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21716. -/
noncomputable def v21716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39479 group7_39479_valid 8 ⟨7, 39479, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21717. -/
noncomputable def v21717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39479 group7_39479_valid 9 ⟨7, 39479, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21718. -/
noncomputable def v21718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39479 group7_39479_valid 10 ⟨7, 39479, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21719. -/
noncomputable def v21719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39479 group7_39479_valid 11 ⟨7, 39479, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21720. -/
noncomputable def v21720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39479 group7_39479_valid 12 ⟨7, 39479, 1, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21721. -/
noncomputable def v21721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39479 group7_39479_valid 13 ⟨7, 39479, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21722. -/
noncomputable def v21722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39479 group7_39479_valid 14 ⟨7, 39479, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21723. -/
noncomputable def v21723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39479 group7_39479_valid 15 ⟨7, 39479, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21724. -/
noncomputable def v21724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39479 group7_39479_valid 16 ⟨7, 39479, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21725. -/
noncomputable def v21725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39479 group7_39479_valid 17 ⟨7, 39479, 5, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21726. -/
noncomputable def v21726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39479 group7_39479_valid 18 ⟨7, 39479, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21727. -/
noncomputable def v21727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39479 group7_39479_valid 19 ⟨7, 39479, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21728. -/
noncomputable def v21728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39479 group7_39479_valid 20 ⟨7, 39479, 9, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21729. -/
noncomputable def v21729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39479 group7_39479_valid 21 ⟨7, 39479, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21730. -/
noncomputable def v21730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39479 group7_39479_valid 22 ⟨7, 39479, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21731. -/
noncomputable def v21731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39479 group7_39479_valid 23 ⟨7, 39479, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21732. -/
noncomputable def v21732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39479 group7_39479_valid 24 ⟨7, 39479, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 39487. -/
noncomputable def group7Mask39487 : List PatternKey := [⟨7, 39487, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 39487, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39487, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39487, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39487, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39487,
    0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39487, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39487, 1, 2,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39487, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39487, 1, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39487, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39487, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 39487, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39487, 5, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 39487, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39487, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39487, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39487, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39487, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_39487_valid : ∀ k ∈ group7Mask39487, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (39487 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 21733. -/
noncomputable def v21733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39487 group7_39487_valid 0 ⟨7, 39487, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21734. -/
noncomputable def v21734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39487 group7_39487_valid 1 ⟨7, 39487, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21735. -/
noncomputable def v21735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39487 group7_39487_valid 2 ⟨7, 39487, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21736. -/
noncomputable def v21736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39487 group7_39487_valid 3 ⟨7, 39487, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21737. -/
noncomputable def v21737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39487 group7_39487_valid 4 ⟨7, 39487, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21738. -/
noncomputable def v21738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39487 group7_39487_valid 5 ⟨7, 39487, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21739. -/
noncomputable def v21739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39487 group7_39487_valid 6 ⟨7, 39487, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21740. -/
noncomputable def v21740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39487 group7_39487_valid 7 ⟨7, 39487, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21741. -/
noncomputable def v21741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39487 group7_39487_valid 8 ⟨7, 39487, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21742. -/
noncomputable def v21742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39487 group7_39487_valid 9 ⟨7, 39487, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21743. -/
noncomputable def v21743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39487 group7_39487_valid 10 ⟨7, 39487, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21744. -/
noncomputable def v21744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39487 group7_39487_valid 11 ⟨7, 39487, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21745. -/
noncomputable def v21745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39487 group7_39487_valid 12 ⟨7, 39487, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21746. -/
noncomputable def v21746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39487 group7_39487_valid 13 ⟨7, 39487, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21747. -/
noncomputable def v21747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39487 group7_39487_valid 14 ⟨7, 39487, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21748. -/
noncomputable def v21748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39487 group7_39487_valid 15 ⟨7, 39487, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21749. -/
noncomputable def v21749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39487 group7_39487_valid 16 ⟨7, 39487, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21750. -/
noncomputable def v21750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39487 group7_39487_valid 17 ⟨7, 39487, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21751. -/
noncomputable def v21751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39487 group7_39487_valid 18 ⟨7, 39487, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 39522. -/
noncomputable def group7Mask39522 : List PatternKey := [⟨7, 39522, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 39522, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39522, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39522, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39522, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39522,
    1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39522, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39522, 5, 9,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39522, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39522, 5, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 39522, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39522, 11, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39522, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39522, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩]
theorem group7_39522_valid : ∀ k ∈ group7Mask39522, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (39522 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 21752. -/
noncomputable def v21752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39522 group7_39522_valid 0 ⟨7, 39522, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21753. -/
noncomputable def v21753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39522 group7_39522_valid 1 ⟨7, 39522, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21754. -/
noncomputable def v21754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39522 group7_39522_valid 2 ⟨7, 39522, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21755. -/
noncomputable def v21755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39522 group7_39522_valid 3 ⟨7, 39522, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21756. -/
noncomputable def v21756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39522 group7_39522_valid 4 ⟨7, 39522, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21757. -/
noncomputable def v21757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39522 group7_39522_valid 5 ⟨7, 39522, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21758. -/
noncomputable def v21758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39522 group7_39522_valid 6 ⟨7, 39522, 5, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21759. -/
noncomputable def v21759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39522 group7_39522_valid 7 ⟨7, 39522, 5, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21760. -/
noncomputable def v21760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39522 group7_39522_valid 8 ⟨7, 39522, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21761. -/
noncomputable def v21761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39522 group7_39522_valid 9 ⟨7, 39522, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21762. -/
noncomputable def v21762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39522 group7_39522_valid 10 ⟨7, 39522, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21763. -/
noncomputable def v21763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39522 group7_39522_valid 11 ⟨7, 39522, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21764. -/
noncomputable def v21764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39522 group7_39522_valid 12 ⟨7, 39522, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21765. -/
noncomputable def v21765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39522 group7_39522_valid 13 ⟨7, 39522, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 39523. -/
noncomputable def group7Mask39523 : List PatternKey := [⟨7, 39523, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 39523, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39523, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39523, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39523, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39523,
    1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39523, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39523, 1, 6, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39523, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39523, 1, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39523, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39523, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 39523, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39523, 5, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 39523, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39523, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 39523, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39523, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39523, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_39523_valid : ∀ k ∈ group7Mask39523, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (39523 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 21766. -/
noncomputable def v21766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39523 group7_39523_valid 0 ⟨7, 39523, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21767. -/
noncomputable def v21767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39523 group7_39523_valid 1 ⟨7, 39523, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21768. -/
noncomputable def v21768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39523 group7_39523_valid 2 ⟨7, 39523, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21769. -/
noncomputable def v21769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39523 group7_39523_valid 3 ⟨7, 39523, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21770. -/
noncomputable def v21770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39523 group7_39523_valid 4 ⟨7, 39523, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21771. -/
noncomputable def v21771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39523 group7_39523_valid 5 ⟨7, 39523, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21772. -/
noncomputable def v21772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39523 group7_39523_valid 6 ⟨7, 39523, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21773. -/
noncomputable def v21773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39523 group7_39523_valid 7 ⟨7, 39523, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21774. -/
noncomputable def v21774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39523 group7_39523_valid 8 ⟨7, 39523, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21775. -/
noncomputable def v21775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39523 group7_39523_valid 9 ⟨7, 39523, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21776. -/
noncomputable def v21776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39523 group7_39523_valid 10 ⟨7, 39523, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21777. -/
noncomputable def v21777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39523 group7_39523_valid 11 ⟨7, 39523, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21778. -/
noncomputable def v21778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39523 group7_39523_valid 12 ⟨7, 39523, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21779. -/
noncomputable def v21779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39523 group7_39523_valid 13 ⟨7, 39523, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21780. -/
noncomputable def v21780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39523 group7_39523_valid 14 ⟨7, 39523, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21781. -/
noncomputable def v21781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39523 group7_39523_valid 15 ⟨7, 39523, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21782. -/
noncomputable def v21782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39523 group7_39523_valid 16 ⟨7, 39523, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21783. -/
noncomputable def v21783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39523 group7_39523_valid 17 ⟨7, 39523, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21784. -/
noncomputable def v21784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39523 group7_39523_valid 18 ⟨7, 39523, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 39524. -/
noncomputable def group7Mask39524 : List PatternKey := [⟨7, 39524, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 39524, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39524, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39524, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39524, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39524,
    2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39524, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39524, 5, 5,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39524, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39524, 5, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39524, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39524, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 39524, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39524, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 39524, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39524, 12, 15, #[0, 0, 0, 0, 0, 0, 0
    ]⟩]
theorem group7_39524_valid : ∀ k ∈ group7Mask39524, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (39524 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 21785. -/
noncomputable def v21785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39524 group7_39524_valid 0 ⟨7, 39524, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21786. -/
noncomputable def v21786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39524 group7_39524_valid 1 ⟨7, 39524, 2, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21787. -/
noncomputable def v21787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39524 group7_39524_valid 2 ⟨7, 39524, 2, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21788. -/
noncomputable def v21788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39524 group7_39524_valid 3 ⟨7, 39524, 2, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21789. -/
noncomputable def v21789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39524 group7_39524_valid 4 ⟨7, 39524, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21790. -/
noncomputable def v21790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39524 group7_39524_valid 5 ⟨7, 39524, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21791. -/
noncomputable def v21791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39524 group7_39524_valid 6 ⟨7, 39524, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21792. -/
noncomputable def v21792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39524 group7_39524_valid 7 ⟨7, 39524, 5, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21793. -/
noncomputable def v21793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39524 group7_39524_valid 8 ⟨7, 39524, 5, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21794. -/
noncomputable def v21794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39524 group7_39524_valid 9 ⟨7, 39524, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21795. -/
noncomputable def v21795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39524 group7_39524_valid 10 ⟨7, 39524, 5, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21796. -/
noncomputable def v21796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39524 group7_39524_valid 11 ⟨7, 39524, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21797. -/
noncomputable def v21797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39524 group7_39524_valid 12 ⟨7, 39524, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21798. -/
noncomputable def v21798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39524 group7_39524_valid 13 ⟨7, 39524, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21799. -/
noncomputable def v21799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39524 group7_39524_valid 14 ⟨7, 39524, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21800. -/
noncomputable def v21800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39524 group7_39524_valid 15 ⟨7, 39524, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 39525. -/
noncomputable def group7Mask39525 : List PatternKey := [⟨7, 39525, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 39525, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39525, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39525, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39525, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39525,
    2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39525, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39525, 2, 6, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39525, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39525, 2, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39525, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39525, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 39525, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39525, 5, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 39525, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39525, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39525, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39525, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39525, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39525, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39525, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_39525_valid : ∀ k ∈ group7Mask39525, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (39525 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 21801. -/
noncomputable def v21801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39525 group7_39525_valid 0 ⟨7, 39525, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21802. -/
noncomputable def v21802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39525 group7_39525_valid 1 ⟨7, 39525, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21803. -/
noncomputable def v21803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39525 group7_39525_valid 2 ⟨7, 39525, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21804. -/
noncomputable def v21804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39525 group7_39525_valid 3 ⟨7, 39525, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21805. -/
noncomputable def v21805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39525 group7_39525_valid 4 ⟨7, 39525, 0, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21806. -/
noncomputable def v21806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39525 group7_39525_valid 5 ⟨7, 39525, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21807. -/
noncomputable def v21807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39525 group7_39525_valid 6 ⟨7, 39525, 2, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21808. -/
noncomputable def v21808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39525 group7_39525_valid 7 ⟨7, 39525, 2, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21809. -/
noncomputable def v21809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39525 group7_39525_valid 8 ⟨7, 39525, 2, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21810. -/
noncomputable def v21810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39525 group7_39525_valid 9 ⟨7, 39525, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21811. -/
noncomputable def v21811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39525 group7_39525_valid 10 ⟨7, 39525, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21812. -/
noncomputable def v21812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39525 group7_39525_valid 11 ⟨7, 39525, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21813. -/
noncomputable def v21813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39525 group7_39525_valid 12 ⟨7, 39525, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21814. -/
noncomputable def v21814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39525 group7_39525_valid 13 ⟨7, 39525, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21815. -/
noncomputable def v21815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39525 group7_39525_valid 14 ⟨7, 39525, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21816. -/
noncomputable def v21816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39525 group7_39525_valid 15 ⟨7, 39525, 5, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21817. -/
noncomputable def v21817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39525 group7_39525_valid 16 ⟨7, 39525, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21818. -/
noncomputable def v21818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39525 group7_39525_valid 17 ⟨7, 39525, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21819. -/
noncomputable def v21819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39525 group7_39525_valid 18 ⟨7, 39525, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21820. -/
noncomputable def v21820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39525 group7_39525_valid 19 ⟨7, 39525, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21821. -/
noncomputable def v21821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39525 group7_39525_valid 20 ⟨7, 39525, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 39526. -/
noncomputable def group7Mask39526 : List PatternKey := [⟨7, 39526, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 39526, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39526, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39526, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39526, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39526,
    1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39526, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39526, 1, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39526, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39526, 2, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39526, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39526, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 39526, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39526, 2, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 39526, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39526, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39526, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39526, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39526,
    5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39526, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39526, 5, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39526, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39526, 6, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39526, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39526, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 39526, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39526, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 39526, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39526, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 39526, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39526, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39526, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39526, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39526, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39526, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39526, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_39526_valid : ∀ k ∈ group7Mask39526, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (39526 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 21822. -/
noncomputable def v21822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 0 ⟨7, 39526, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21823. -/
noncomputable def v21823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 1 ⟨7, 39526, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21824. -/
noncomputable def v21824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 2 ⟨7, 39526, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21825. -/
noncomputable def v21825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 3 ⟨7, 39526, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21826. -/
noncomputable def v21826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 4 ⟨7, 39526, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21827. -/
noncomputable def v21827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 5 ⟨7, 39526, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21828. -/
noncomputable def v21828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 6 ⟨7, 39526, 1, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21829. -/
noncomputable def v21829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 7 ⟨7, 39526, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21830. -/
noncomputable def v21830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 8 ⟨7, 39526, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21831. -/
noncomputable def v21831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 9 ⟨7, 39526, 2, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21832. -/
noncomputable def v21832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 10 ⟨7, 39526, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21833. -/
noncomputable def v21833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 11 ⟨7, 39526, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21834. -/
noncomputable def v21834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 12 ⟨7, 39526, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21835. -/
noncomputable def v21835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 13 ⟨7, 39526, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21836. -/
noncomputable def v21836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 14 ⟨7, 39526, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21837. -/
noncomputable def v21837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 15 ⟨7, 39526, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21838. -/
noncomputable def v21838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 16 ⟨7, 39526, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21839. -/
noncomputable def v21839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 17 ⟨7, 39526, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21840. -/
noncomputable def v21840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 18 ⟨7, 39526, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21841. -/
noncomputable def v21841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 19 ⟨7, 39526, 5, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21842. -/
noncomputable def v21842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 20 ⟨7, 39526, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21843. -/
noncomputable def v21843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 21 ⟨7, 39526, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21844. -/
noncomputable def v21844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 22 ⟨7, 39526, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21845. -/
noncomputable def v21845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 23 ⟨7, 39526, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21846. -/
noncomputable def v21846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 24 ⟨7, 39526, 6, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21847. -/
noncomputable def v21847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 25 ⟨7, 39526, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21848. -/
noncomputable def v21848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 26 ⟨7, 39526, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21849. -/
noncomputable def v21849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 27 ⟨7, 39526, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21850. -/
noncomputable def v21850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 28 ⟨7, 39526, 9, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21851. -/
noncomputable def v21851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 29 ⟨7, 39526, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21852. -/
noncomputable def v21852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 30 ⟨7, 39526, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21853. -/
noncomputable def v21853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 31 ⟨7, 39526, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21854. -/
noncomputable def v21854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 32 ⟨7, 39526, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21855. -/
noncomputable def v21855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 33 ⟨7, 39526, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21856. -/
noncomputable def v21856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 34 ⟨7, 39526, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21857. -/
noncomputable def v21857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39526 group7_39526_valid 35 ⟨7, 39526, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 39527. -/
noncomputable def group7Mask39527 : List PatternKey := [⟨7, 39527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 39527, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39527, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527,
    0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 0, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 1, 1, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39527, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 39527, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 39527, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39527, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527,
    2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 2, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 2, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39527, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 39527, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 5, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 39527, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39527, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527,
    6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 6, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 9, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39527, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 39527, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 39527, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 39527, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39527, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_39527_valid : ∀ k ∈ group7Mask39527, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (39527 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 21858. -/
noncomputable def v21858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 0 ⟨7, 39527, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21859. -/
noncomputable def v21859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 1 ⟨7, 39527, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21860. -/
noncomputable def v21860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 2 ⟨7, 39527, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21861. -/
noncomputable def v21861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 3 ⟨7, 39527, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21862. -/
noncomputable def v21862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 4 ⟨7, 39527, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21863. -/
noncomputable def v21863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 5 ⟨7, 39527, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21864. -/
noncomputable def v21864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 6 ⟨7, 39527, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21865. -/
noncomputable def v21865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 7 ⟨7, 39527, 0, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21866. -/
noncomputable def v21866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 8 ⟨7, 39527, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21867. -/
noncomputable def v21867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 9 ⟨7, 39527, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21868. -/
noncomputable def v21868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 10 ⟨7, 39527, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21869. -/
noncomputable def v21869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 11 ⟨7, 39527, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21870. -/
noncomputable def v21870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 12 ⟨7, 39527, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21871. -/
noncomputable def v21871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 13 ⟨7, 39527, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21872. -/
noncomputable def v21872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 14 ⟨7, 39527, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21873. -/
noncomputable def v21873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 15 ⟨7, 39527, 1, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21874. -/
noncomputable def v21874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 16 ⟨7, 39527, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21875. -/
noncomputable def v21875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 17 ⟨7, 39527, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21876. -/
noncomputable def v21876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 18 ⟨7, 39527, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21877. -/
noncomputable def v21877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 19 ⟨7, 39527, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21878. -/
noncomputable def v21878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 20 ⟨7, 39527, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21879. -/
noncomputable def v21879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 21 ⟨7, 39527, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21880. -/
noncomputable def v21880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 22 ⟨7, 39527, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21881. -/
noncomputable def v21881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 23 ⟨7, 39527, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21882. -/
noncomputable def v21882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 24 ⟨7, 39527, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21883. -/
noncomputable def v21883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 25 ⟨7, 39527, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21884. -/
noncomputable def v21884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 26 ⟨7, 39527, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21885. -/
noncomputable def v21885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 27 ⟨7, 39527, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21886. -/
noncomputable def v21886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 28 ⟨7, 39527, 5, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21887. -/
noncomputable def v21887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 29 ⟨7, 39527, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21888. -/
noncomputable def v21888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 30 ⟨7, 39527, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21889. -/
noncomputable def v21889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 31 ⟨7, 39527, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21890. -/
noncomputable def v21890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 32 ⟨7, 39527, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21891. -/
noncomputable def v21891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 33 ⟨7, 39527, 6, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21892. -/
noncomputable def v21892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 34 ⟨7, 39527, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21893. -/
noncomputable def v21893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 35 ⟨7, 39527, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21894. -/
noncomputable def v21894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 36 ⟨7, 39527, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21895. -/
noncomputable def v21895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 37 ⟨7, 39527, 9, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21896. -/
noncomputable def v21896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 38 ⟨7, 39527, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21897. -/
noncomputable def v21897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 39 ⟨7, 39527, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21898. -/
noncomputable def v21898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 40 ⟨7, 39527, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21899. -/
noncomputable def v21899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 41 ⟨7, 39527, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21900. -/
noncomputable def v21900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 42 ⟨7, 39527, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21901. -/
noncomputable def v21901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 43 ⟨7, 39527, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21902. -/
noncomputable def v21902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39527 group7_39527_valid 44 ⟨7, 39527, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 39532. -/
noncomputable def group7Mask39532 : List PatternKey := [⟨7, 39532, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 39532, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39532, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39532, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39532, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39532,
    2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39532, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39532, 2, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39532, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39532, 5, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39532, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39532, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 39532, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39532, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 39532, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39532, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39532, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39532, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39532,
    9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39532, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39532, 11,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39532, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39532, 11, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39532, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_39532_valid : ∀ k ∈ group7Mask39532, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (39532 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 21903. -/
noncomputable def v21903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39532 group7_39532_valid 0 ⟨7, 39532, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21904. -/
noncomputable def v21904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39532 group7_39532_valid 1 ⟨7, 39532, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21905. -/
noncomputable def v21905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39532 group7_39532_valid 2 ⟨7, 39532, 2, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21906. -/
noncomputable def v21906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39532 group7_39532_valid 3 ⟨7, 39532, 2, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21907. -/
noncomputable def v21907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39532 group7_39532_valid 4 ⟨7, 39532, 2, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21908. -/
noncomputable def v21908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39532 group7_39532_valid 5 ⟨7, 39532, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21909. -/
noncomputable def v21909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39532 group7_39532_valid 6 ⟨7, 39532, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21910. -/
noncomputable def v21910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39532 group7_39532_valid 7 ⟨7, 39532, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21911. -/
noncomputable def v21911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39532 group7_39532_valid 8 ⟨7, 39532, 5, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21912. -/
noncomputable def v21912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39532 group7_39532_valid 9 ⟨7, 39532, 5, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21913. -/
noncomputable def v21913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39532 group7_39532_valid 10 ⟨7, 39532, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21914. -/
noncomputable def v21914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39532 group7_39532_valid 11 ⟨7, 39532, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21915. -/
noncomputable def v21915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39532 group7_39532_valid 12 ⟨7, 39532, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21916. -/
noncomputable def v21916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39532 group7_39532_valid 13 ⟨7, 39532, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21917. -/
noncomputable def v21917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39532 group7_39532_valid 14 ⟨7, 39532, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21918. -/
noncomputable def v21918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39532 group7_39532_valid 15 ⟨7, 39532, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21919. -/
noncomputable def v21919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39532 group7_39532_valid 16 ⟨7, 39532, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21920. -/
noncomputable def v21920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39532 group7_39532_valid 17 ⟨7, 39532, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21921. -/
noncomputable def v21921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39532 group7_39532_valid 18 ⟨7, 39532, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21922. -/
noncomputable def v21922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39532 group7_39532_valid 19 ⟨7, 39532, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21923. -/
noncomputable def v21923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39532 group7_39532_valid 20 ⟨7, 39532, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21924. -/
noncomputable def v21924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39532 group7_39532_valid 21 ⟨7, 39532, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21925. -/
noncomputable def v21925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39532 group7_39532_valid 22 ⟨7, 39532, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 21926. -/
noncomputable def v21926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39532 group7_39532_valid 23 ⟨7, 39532, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
end EN.Certificate.SharedKeys
