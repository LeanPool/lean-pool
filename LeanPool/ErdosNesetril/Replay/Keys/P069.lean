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
/-- The canonical keys on 7 active vertices and adjacency mask 122687. -/
noncomputable def group7Mask122687 : List PatternKey := [⟨7, 122687, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 122687, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122687, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122687, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122687, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122687, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122687, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122687, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122687, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122687, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122687, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122687, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122687, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122687, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122687, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122687, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122687, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122687, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122687, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122687, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122687, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122687, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122687, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122687, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122687, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122687, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122687, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122687, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122687, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122687, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_122687_valid : ∀ k ∈ group7Mask122687, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (122687 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 42274. -/
noncomputable def v42274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 0 ⟨7, 122687, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42275. -/
noncomputable def v42275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 1 ⟨7, 122687, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42276. -/
noncomputable def v42276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 2 ⟨7, 122687, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42277. -/
noncomputable def v42277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 3 ⟨7, 122687, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42278. -/
noncomputable def v42278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 4 ⟨7, 122687, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42279. -/
noncomputable def v42279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 5 ⟨7, 122687, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42280. -/
noncomputable def v42280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 6 ⟨7, 122687, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42281. -/
noncomputable def v42281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 7 ⟨7, 122687, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42282. -/
noncomputable def v42282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 8 ⟨7, 122687, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42283. -/
noncomputable def v42283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 9 ⟨7, 122687, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42284. -/
noncomputable def v42284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 10 ⟨7, 122687, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42285. -/
noncomputable def v42285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 11 ⟨7, 122687, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42286. -/
noncomputable def v42286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 12 ⟨7, 122687, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42287. -/
noncomputable def v42287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 13 ⟨7, 122687, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42288. -/
noncomputable def v42288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 14 ⟨7, 122687, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42289. -/
noncomputable def v42289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 15 ⟨7, 122687, 1, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42290. -/
noncomputable def v42290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 16 ⟨7, 122687, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42291. -/
noncomputable def v42291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 17 ⟨7, 122687, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42292. -/
noncomputable def v42292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 18 ⟨7, 122687, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42293. -/
noncomputable def v42293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 19 ⟨7, 122687, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42294. -/
noncomputable def v42294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 20 ⟨7, 122687, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42295. -/
noncomputable def v42295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 21 ⟨7, 122687, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42296. -/
noncomputable def v42296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 22 ⟨7, 122687, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42297. -/
noncomputable def v42297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 23 ⟨7, 122687, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42298. -/
noncomputable def v42298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 24 ⟨7, 122687, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42299. -/
noncomputable def v42299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 25 ⟨7, 122687, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42300. -/
noncomputable def v42300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 26 ⟨7, 122687, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42301. -/
noncomputable def v42301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 27 ⟨7, 122687, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42302. -/
noncomputable def v42302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 28 ⟨7, 122687, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42303. -/
noncomputable def v42303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 29 ⟨7, 122687, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42304. -/
noncomputable def v42304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 30 ⟨7, 122687, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42305. -/
noncomputable def v42305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 31 ⟨7, 122687, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42306. -/
noncomputable def v42306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 32 ⟨7, 122687, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42307. -/
noncomputable def v42307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 33 ⟨7, 122687, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42308. -/
noncomputable def v42308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 34 ⟨7, 122687, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42309. -/
noncomputable def v42309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 35 ⟨7, 122687, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42310. -/
noncomputable def v42310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 36 ⟨7, 122687, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42311. -/
noncomputable def v42311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 37 ⟨7, 122687, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42312. -/
noncomputable def v42312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 38 ⟨7, 122687, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42313. -/
noncomputable def v42313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 39 ⟨7, 122687, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42314. -/
noncomputable def v42314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 40 ⟨7, 122687, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42315. -/
noncomputable def v42315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 41 ⟨7, 122687, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42316. -/
noncomputable def v42316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 42 ⟨7, 122687, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42317. -/
noncomputable def v42317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 43 ⟨7, 122687, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42318. -/
noncomputable def v42318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 44 ⟨7, 122687, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42319. -/
noncomputable def v42319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 45 ⟨7, 122687, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42320. -/
noncomputable def v42320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 46 ⟨7, 122687, 9, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42321. -/
noncomputable def v42321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 47 ⟨7, 122687, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42322. -/
noncomputable def v42322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 48 ⟨7, 122687, 9, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42323. -/
noncomputable def v42323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 49 ⟨7, 122687, 9, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42324. -/
noncomputable def v42324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 50 ⟨7, 122687, 9, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42325. -/
noncomputable def v42325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 51 ⟨7, 122687, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42326. -/
noncomputable def v42326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 52 ⟨7, 122687, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42327. -/
noncomputable def v42327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 53 ⟨7, 122687, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42328. -/
noncomputable def v42328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 54 ⟨7, 122687, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42329. -/
noncomputable def v42329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 55 ⟨7, 122687, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42330. -/
noncomputable def v42330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 56 ⟨7, 122687, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42331. -/
noncomputable def v42331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 57 ⟨7, 122687, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42332. -/
noncomputable def v42332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 58 ⟨7, 122687, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42333. -/
noncomputable def v42333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122687 group7_122687_valid 59 ⟨7, 122687, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 122746. -/
noncomputable def group7Mask122746 : List PatternKey := [⟨7, 122746, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 122746, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122746, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122746, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122746, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122746, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122746, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122746, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122746, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122746, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122746, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122746, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122746, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122746, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122746, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122746, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122746, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122746, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122746, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122746, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122746, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122746, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122746, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122746, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122746, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122746, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122746, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122746, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_122746_valid : ∀ k ∈ group7Mask122746, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (122746 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 42334. -/
noncomputable def v42334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 0 ⟨7, 122746, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42335. -/
noncomputable def v42335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 1 ⟨7, 122746, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42336. -/
noncomputable def v42336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 2 ⟨7, 122746, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42337. -/
noncomputable def v42337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 3 ⟨7, 122746, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42338. -/
noncomputable def v42338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 4 ⟨7, 122746, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42339. -/
noncomputable def v42339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 5 ⟨7, 122746, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42340. -/
noncomputable def v42340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 6 ⟨7, 122746, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42341. -/
noncomputable def v42341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 7 ⟨7, 122746, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42342. -/
noncomputable def v42342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 8 ⟨7, 122746, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42343. -/
noncomputable def v42343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 9 ⟨7, 122746, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42344. -/
noncomputable def v42344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 10 ⟨7, 122746, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42345. -/
noncomputable def v42345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 11 ⟨7, 122746, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42346. -/
noncomputable def v42346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 12 ⟨7, 122746, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42347. -/
noncomputable def v42347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 13 ⟨7, 122746, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42348. -/
noncomputable def v42348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 14 ⟨7, 122746, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42349. -/
noncomputable def v42349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 15 ⟨7, 122746, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42350. -/
noncomputable def v42350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 16 ⟨7, 122746, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42351. -/
noncomputable def v42351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 17 ⟨7, 122746, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42352. -/
noncomputable def v42352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 18 ⟨7, 122746, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42353. -/
noncomputable def v42353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 19 ⟨7, 122746, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42354. -/
noncomputable def v42354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 20 ⟨7, 122746, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42355. -/
noncomputable def v42355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 21 ⟨7, 122746, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42356. -/
noncomputable def v42356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 22 ⟨7, 122746, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42357. -/
noncomputable def v42357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 23 ⟨7, 122746, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42358. -/
noncomputable def v42358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 24 ⟨7, 122746, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42359. -/
noncomputable def v42359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 25 ⟨7, 122746, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42360. -/
noncomputable def v42360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 26 ⟨7, 122746, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42361. -/
noncomputable def v42361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 27 ⟨7, 122746, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42362. -/
noncomputable def v42362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 28 ⟨7, 122746, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42363. -/
noncomputable def v42363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 29 ⟨7, 122746, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42364. -/
noncomputable def v42364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 30 ⟨7, 122746, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42365. -/
noncomputable def v42365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 31 ⟨7, 122746, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42366. -/
noncomputable def v42366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 32 ⟨7, 122746, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42367. -/
noncomputable def v42367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 33 ⟨7, 122746, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42368. -/
noncomputable def v42368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 34 ⟨7, 122746, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42369. -/
noncomputable def v42369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 35 ⟨7, 122746, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42370. -/
noncomputable def v42370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 36 ⟨7, 122746, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42371. -/
noncomputable def v42371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 37 ⟨7, 122746, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42372. -/
noncomputable def v42372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 38 ⟨7, 122746, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42373. -/
noncomputable def v42373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 39 ⟨7, 122746, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42374. -/
noncomputable def v42374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 40 ⟨7, 122746, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42375. -/
noncomputable def v42375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 41 ⟨7, 122746, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42376. -/
noncomputable def v42376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 42 ⟨7, 122746, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42377. -/
noncomputable def v42377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 43 ⟨7, 122746, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42378. -/
noncomputable def v42378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 44 ⟨7, 122746, 11, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42379. -/
noncomputable def v42379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 45 ⟨7, 122746, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42380. -/
noncomputable def v42380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 46 ⟨7, 122746, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42381. -/
noncomputable def v42381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 47 ⟨7, 122746, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42382. -/
noncomputable def v42382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 48 ⟨7, 122746, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42383. -/
noncomputable def v42383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 49 ⟨7, 122746, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42384. -/
noncomputable def v42384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 50 ⟨7, 122746, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42385. -/
noncomputable def v42385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 51 ⟨7, 122746, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42386. -/
noncomputable def v42386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 52 ⟨7, 122746, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42387. -/
noncomputable def v42387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 53 ⟨7, 122746, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42388. -/
noncomputable def v42388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122746 group7_122746_valid 54 ⟨7, 122746, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 122747. -/
noncomputable def group7Mask122747 : List PatternKey := [⟨7, 122747, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 122747, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122747, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122747, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122747, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122747, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122747, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122747, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122747, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122747, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122747, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122747, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122747, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122747, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122747, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122747, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122747, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122747, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122747, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122747, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122747, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122747, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122747, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122747, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122747, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122747, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122747, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122747, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122747, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122747, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122747, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122747, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122747, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_122747_valid : ∀ k ∈ group7Mask122747, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (122747 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 42389. -/
noncomputable def v42389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 0 ⟨7, 122747, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42390. -/
noncomputable def v42390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 1 ⟨7, 122747, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42391. -/
noncomputable def v42391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 2 ⟨7, 122747, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42392. -/
noncomputable def v42392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 3 ⟨7, 122747, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42393. -/
noncomputable def v42393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 4 ⟨7, 122747, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42394. -/
noncomputable def v42394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 5 ⟨7, 122747, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42395. -/
noncomputable def v42395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 6 ⟨7, 122747, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42396. -/
noncomputable def v42396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 7 ⟨7, 122747, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42397. -/
noncomputable def v42397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 8 ⟨7, 122747, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42398. -/
noncomputable def v42398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 9 ⟨7, 122747, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42399. -/
noncomputable def v42399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 10 ⟨7, 122747, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42400. -/
noncomputable def v42400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 11 ⟨7, 122747, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42401. -/
noncomputable def v42401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 12 ⟨7, 122747, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42402. -/
noncomputable def v42402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 13 ⟨7, 122747, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42403. -/
noncomputable def v42403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 14 ⟨7, 122747, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42404. -/
noncomputable def v42404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 15 ⟨7, 122747, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42405. -/
noncomputable def v42405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 16 ⟨7, 122747, 1, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42406. -/
noncomputable def v42406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 17 ⟨7, 122747, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42407. -/
noncomputable def v42407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 18 ⟨7, 122747, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42408. -/
noncomputable def v42408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 19 ⟨7, 122747, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42409. -/
noncomputable def v42409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 20 ⟨7, 122747, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42410. -/
noncomputable def v42410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 21 ⟨7, 122747, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42411. -/
noncomputable def v42411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 22 ⟨7, 122747, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42412. -/
noncomputable def v42412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 23 ⟨7, 122747, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42413. -/
noncomputable def v42413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 24 ⟨7, 122747, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42414. -/
noncomputable def v42414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 25 ⟨7, 122747, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42415. -/
noncomputable def v42415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 26 ⟨7, 122747, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42416. -/
noncomputable def v42416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 27 ⟨7, 122747, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42417. -/
noncomputable def v42417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 28 ⟨7, 122747, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42418. -/
noncomputable def v42418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 29 ⟨7, 122747, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42419. -/
noncomputable def v42419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 30 ⟨7, 122747, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42420. -/
noncomputable def v42420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 31 ⟨7, 122747, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42421. -/
noncomputable def v42421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 32 ⟨7, 122747, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42422. -/
noncomputable def v42422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 33 ⟨7, 122747, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42423. -/
noncomputable def v42423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 34 ⟨7, 122747, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42424. -/
noncomputable def v42424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 35 ⟨7, 122747, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42425. -/
noncomputable def v42425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 36 ⟨7, 122747, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42426. -/
noncomputable def v42426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 37 ⟨7, 122747, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42427. -/
noncomputable def v42427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 38 ⟨7, 122747, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42428. -/
noncomputable def v42428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 39 ⟨7, 122747, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42429. -/
noncomputable def v42429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 40 ⟨7, 122747, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42430. -/
noncomputable def v42430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 41 ⟨7, 122747, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42431. -/
noncomputable def v42431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 42 ⟨7, 122747, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42432. -/
noncomputable def v42432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 43 ⟨7, 122747, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42433. -/
noncomputable def v42433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 44 ⟨7, 122747, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42434. -/
noncomputable def v42434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 45 ⟨7, 122747, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42435. -/
noncomputable def v42435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 46 ⟨7, 122747, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42436. -/
noncomputable def v42436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 47 ⟨7, 122747, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42437. -/
noncomputable def v42437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 48 ⟨7, 122747, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42438. -/
noncomputable def v42438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 49 ⟨7, 122747, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42439. -/
noncomputable def v42439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 50 ⟨7, 122747, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42440. -/
noncomputable def v42440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 51 ⟨7, 122747, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42441. -/
noncomputable def v42441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 52 ⟨7, 122747, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42442. -/
noncomputable def v42442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 53 ⟨7, 122747, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42443. -/
noncomputable def v42443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 54 ⟨7, 122747, 11, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42444. -/
noncomputable def v42444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 55 ⟨7, 122747, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42445. -/
noncomputable def v42445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 56 ⟨7, 122747, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42446. -/
noncomputable def v42446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 57 ⟨7, 122747, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42447. -/
noncomputable def v42447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 58 ⟨7, 122747, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42448. -/
noncomputable def v42448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 59 ⟨7, 122747, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42449. -/
noncomputable def v42449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 60 ⟨7, 122747, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42450. -/
noncomputable def v42450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 61 ⟨7, 122747, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42451. -/
noncomputable def v42451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 62 ⟨7, 122747, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42452. -/
noncomputable def v42452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 63 ⟨7, 122747, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42453. -/
noncomputable def v42453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122747 group7_122747_valid 64 ⟨7, 122747, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 122748. -/
noncomputable def group7Mask122748 : List PatternKey := [⟨7, 122748, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 122748, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122748, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122748, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122748, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122748, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122748, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122748, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122748, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122748, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122748, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122748, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122748, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122748, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122748, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122748, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122748, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122748, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122748, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122748, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122748, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122748, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122748, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122748, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122748, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_122748_valid : ∀ k ∈ group7Mask122748, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (122748 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 42454. -/
noncomputable def v42454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 0 ⟨7, 122748, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42455. -/
noncomputable def v42455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 1 ⟨7, 122748, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42456. -/
noncomputable def v42456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 2 ⟨7, 122748, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42457. -/
noncomputable def v42457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 3 ⟨7, 122748, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42458. -/
noncomputable def v42458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 4 ⟨7, 122748, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42459. -/
noncomputable def v42459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 5 ⟨7, 122748, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42460. -/
noncomputable def v42460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 6 ⟨7, 122748, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42461. -/
noncomputable def v42461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 7 ⟨7, 122748, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42462. -/
noncomputable def v42462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 8 ⟨7, 122748, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42463. -/
noncomputable def v42463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 9 ⟨7, 122748, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42464. -/
noncomputable def v42464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 10 ⟨7, 122748, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42465. -/
noncomputable def v42465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 11 ⟨7, 122748, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42466. -/
noncomputable def v42466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 12 ⟨7, 122748, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42467. -/
noncomputable def v42467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 13 ⟨7, 122748, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42468. -/
noncomputable def v42468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 14 ⟨7, 122748, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42469. -/
noncomputable def v42469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 15 ⟨7, 122748, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42470. -/
noncomputable def v42470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 16 ⟨7, 122748, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42471. -/
noncomputable def v42471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 17 ⟨7, 122748, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42472. -/
noncomputable def v42472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 18 ⟨7, 122748, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42473. -/
noncomputable def v42473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 19 ⟨7, 122748, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42474. -/
noncomputable def v42474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 20 ⟨7, 122748, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42475. -/
noncomputable def v42475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 21 ⟨7, 122748, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42476. -/
noncomputable def v42476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 22 ⟨7, 122748, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42477. -/
noncomputable def v42477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 23 ⟨7, 122748, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42478. -/
noncomputable def v42478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 24 ⟨7, 122748, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42479. -/
noncomputable def v42479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 25 ⟨7, 122748, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42480. -/
noncomputable def v42480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 26 ⟨7, 122748, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42481. -/
noncomputable def v42481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 27 ⟨7, 122748, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42482. -/
noncomputable def v42482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 28 ⟨7, 122748, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42483. -/
noncomputable def v42483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 29 ⟨7, 122748, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42484. -/
noncomputable def v42484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 30 ⟨7, 122748, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42485. -/
noncomputable def v42485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 31 ⟨7, 122748, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42486. -/
noncomputable def v42486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 32 ⟨7, 122748, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42487. -/
noncomputable def v42487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 33 ⟨7, 122748, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42488. -/
noncomputable def v42488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 34 ⟨7, 122748, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42489. -/
noncomputable def v42489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 35 ⟨7, 122748, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42490. -/
noncomputable def v42490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 36 ⟨7, 122748, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42491. -/
noncomputable def v42491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 37 ⟨7, 122748, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42492. -/
noncomputable def v42492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 38 ⟨7, 122748, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42493. -/
noncomputable def v42493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 39 ⟨7, 122748, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42494. -/
noncomputable def v42494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 40 ⟨7, 122748, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42495. -/
noncomputable def v42495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 41 ⟨7, 122748, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42496. -/
noncomputable def v42496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 42 ⟨7, 122748, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42497. -/
noncomputable def v42497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 43 ⟨7, 122748, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42498. -/
noncomputable def v42498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 44 ⟨7, 122748, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42499. -/
noncomputable def v42499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 45 ⟨7, 122748, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42500. -/
noncomputable def v42500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 46 ⟨7, 122748, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42501. -/
noncomputable def v42501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 47 ⟨7, 122748, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42502. -/
noncomputable def v42502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122748 group7_122748_valid 48 ⟨7, 122748, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 122749. -/
noncomputable def group7Mask122749 : List PatternKey := [⟨7, 122749, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 122749, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122749, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122749, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122749, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122749, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122749, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122749, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122749, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122749, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122749, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122749, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122749, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122749, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122749, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122749, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122749, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122749, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122749, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122749, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122749, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122749, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122749, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122749, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122749, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122749, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122749, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122749, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122749, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_122749_valid : ∀ k ∈ group7Mask122749, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (122749 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 42503. -/
noncomputable def v42503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 0 ⟨7, 122749, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42504. -/
noncomputable def v42504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 1 ⟨7, 122749, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42505. -/
noncomputable def v42505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 2 ⟨7, 122749, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42506. -/
noncomputable def v42506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 3 ⟨7, 122749, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42507. -/
noncomputable def v42507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 4 ⟨7, 122749, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42508. -/
noncomputable def v42508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 5 ⟨7, 122749, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42509. -/
noncomputable def v42509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 6 ⟨7, 122749, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42510. -/
noncomputable def v42510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 7 ⟨7, 122749, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42511. -/
noncomputable def v42511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 8 ⟨7, 122749, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42512. -/
noncomputable def v42512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 9 ⟨7, 122749, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42513. -/
noncomputable def v42513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 10 ⟨7, 122749, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42514. -/
noncomputable def v42514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 11 ⟨7, 122749, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42515. -/
noncomputable def v42515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 12 ⟨7, 122749, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42516. -/
noncomputable def v42516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 13 ⟨7, 122749, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42517. -/
noncomputable def v42517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 14 ⟨7, 122749, 2, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42518. -/
noncomputable def v42518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 15 ⟨7, 122749, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42519. -/
noncomputable def v42519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 16 ⟨7, 122749, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42520. -/
noncomputable def v42520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 17 ⟨7, 122749, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42521. -/
noncomputable def v42521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 18 ⟨7, 122749, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42522. -/
noncomputable def v42522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 19 ⟨7, 122749, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42523. -/
noncomputable def v42523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 20 ⟨7, 122749, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42524. -/
noncomputable def v42524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 21 ⟨7, 122749, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42525. -/
noncomputable def v42525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 22 ⟨7, 122749, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42526. -/
noncomputable def v42526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 23 ⟨7, 122749, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42527. -/
noncomputable def v42527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 24 ⟨7, 122749, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42528. -/
noncomputable def v42528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 25 ⟨7, 122749, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42529. -/
noncomputable def v42529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 26 ⟨7, 122749, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42530. -/
noncomputable def v42530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 27 ⟨7, 122749, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42531. -/
noncomputable def v42531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 28 ⟨7, 122749, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42532. -/
noncomputable def v42532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 29 ⟨7, 122749, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42533. -/
noncomputable def v42533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 30 ⟨7, 122749, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42534. -/
noncomputable def v42534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 31 ⟨7, 122749, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42535. -/
noncomputable def v42535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 32 ⟨7, 122749, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42536. -/
noncomputable def v42536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 33 ⟨7, 122749, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42537. -/
noncomputable def v42537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 34 ⟨7, 122749, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42538. -/
noncomputable def v42538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 35 ⟨7, 122749, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42539. -/
noncomputable def v42539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 36 ⟨7, 122749, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42540. -/
noncomputable def v42540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 37 ⟨7, 122749, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42541. -/
noncomputable def v42541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 38 ⟨7, 122749, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42542. -/
noncomputable def v42542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 39 ⟨7, 122749, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42543. -/
noncomputable def v42543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 40 ⟨7, 122749, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42544. -/
noncomputable def v42544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 41 ⟨7, 122749, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42545. -/
noncomputable def v42545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 42 ⟨7, 122749, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42546. -/
noncomputable def v42546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 43 ⟨7, 122749, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42547. -/
noncomputable def v42547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 44 ⟨7, 122749, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42548. -/
noncomputable def v42548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 45 ⟨7, 122749, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42549. -/
noncomputable def v42549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 46 ⟨7, 122749, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42550. -/
noncomputable def v42550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 47 ⟨7, 122749, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42551. -/
noncomputable def v42551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 48 ⟨7, 122749, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42552. -/
noncomputable def v42552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 49 ⟨7, 122749, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42553. -/
noncomputable def v42553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 50 ⟨7, 122749, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42554. -/
noncomputable def v42554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 51 ⟨7, 122749, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42555. -/
noncomputable def v42555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 52 ⟨7, 122749, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42556. -/
noncomputable def v42556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 53 ⟨7, 122749, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42557. -/
noncomputable def v42557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 54 ⟨7, 122749, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42558. -/
noncomputable def v42558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 55 ⟨7, 122749, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42559. -/
noncomputable def v42559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122749 group7_122749_valid 56 ⟨7, 122749, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 122750. -/
noncomputable def group7Mask122750 : List PatternKey := [⟨7, 122750, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 122750, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122750, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_122750_valid : ∀ k ∈ group7Mask122750, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (122750 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 42560. -/
noncomputable def v42560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 0 ⟨7, 122750, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42561. -/
noncomputable def v42561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 1 ⟨7, 122750, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42562. -/
noncomputable def v42562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 2 ⟨7, 122750, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42563. -/
noncomputable def v42563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 3 ⟨7, 122750, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42564. -/
noncomputable def v42564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 4 ⟨7, 122750, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42565. -/
noncomputable def v42565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 5 ⟨7, 122750, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42566. -/
noncomputable def v42566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 6 ⟨7, 122750, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42567. -/
noncomputable def v42567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 7 ⟨7, 122750, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42568. -/
noncomputable def v42568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 8 ⟨7, 122750, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42569. -/
noncomputable def v42569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 9 ⟨7, 122750, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42570. -/
noncomputable def v42570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 10 ⟨7, 122750, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42571. -/
noncomputable def v42571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 11 ⟨7, 122750, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42572. -/
noncomputable def v42572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 12 ⟨7, 122750, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42573. -/
noncomputable def v42573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 13 ⟨7, 122750, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42574. -/
noncomputable def v42574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 14 ⟨7, 122750, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42575. -/
noncomputable def v42575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 15 ⟨7, 122750, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42576. -/
noncomputable def v42576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 16 ⟨7, 122750, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42577. -/
noncomputable def v42577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 17 ⟨7, 122750, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42578. -/
noncomputable def v42578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 18 ⟨7, 122750, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42579. -/
noncomputable def v42579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 19 ⟨7, 122750, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42580. -/
noncomputable def v42580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 20 ⟨7, 122750, 2, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42581. -/
noncomputable def v42581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 21 ⟨7, 122750, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42582. -/
noncomputable def v42582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 22 ⟨7, 122750, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42583. -/
noncomputable def v42583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 23 ⟨7, 122750, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42584. -/
noncomputable def v42584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 24 ⟨7, 122750, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42585. -/
noncomputable def v42585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 25 ⟨7, 122750, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42586. -/
noncomputable def v42586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 26 ⟨7, 122750, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42587. -/
noncomputable def v42587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 27 ⟨7, 122750, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42588. -/
noncomputable def v42588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 28 ⟨7, 122750, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42589. -/
noncomputable def v42589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 29 ⟨7, 122750, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42590. -/
noncomputable def v42590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 30 ⟨7, 122750, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42591. -/
noncomputable def v42591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 31 ⟨7, 122750, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42592. -/
noncomputable def v42592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 32 ⟨7, 122750, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42593. -/
noncomputable def v42593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 33 ⟨7, 122750, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42594. -/
noncomputable def v42594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 34 ⟨7, 122750, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42595. -/
noncomputable def v42595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 35 ⟨7, 122750, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42596. -/
noncomputable def v42596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 36 ⟨7, 122750, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42597. -/
noncomputable def v42597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 37 ⟨7, 122750, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42598. -/
noncomputable def v42598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 38 ⟨7, 122750, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42599. -/
noncomputable def v42599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 39 ⟨7, 122750, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42600. -/
noncomputable def v42600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 40 ⟨7, 122750, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42601. -/
noncomputable def v42601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 41 ⟨7, 122750, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42602. -/
noncomputable def v42602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 42 ⟨7, 122750, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42603. -/
noncomputable def v42603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 43 ⟨7, 122750, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42604. -/
noncomputable def v42604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 44 ⟨7, 122750, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42605. -/
noncomputable def v42605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 45 ⟨7, 122750, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42606. -/
noncomputable def v42606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 46 ⟨7, 122750, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42607. -/
noncomputable def v42607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 47 ⟨7, 122750, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42608. -/
noncomputable def v42608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 48 ⟨7, 122750, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42609. -/
noncomputable def v42609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 49 ⟨7, 122750, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42610. -/
noncomputable def v42610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 50 ⟨7, 122750, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42611. -/
noncomputable def v42611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 51 ⟨7, 122750, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42612. -/
noncomputable def v42612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 52 ⟨7, 122750, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42613. -/
noncomputable def v42613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 53 ⟨7, 122750, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42614. -/
noncomputable def v42614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 54 ⟨7, 122750, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42615. -/
noncomputable def v42615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 55 ⟨7, 122750, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42616. -/
noncomputable def v42616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 56 ⟨7, 122750, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42617. -/
noncomputable def v42617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 57 ⟨7, 122750, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42618. -/
noncomputable def v42618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 58 ⟨7, 122750, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42619. -/
noncomputable def v42619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 59 ⟨7, 122750, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42620. -/
noncomputable def v42620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 60 ⟨7, 122750, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42621. -/
noncomputable def v42621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 61 ⟨7, 122750, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42622. -/
noncomputable def v42622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 62 ⟨7, 122750, 6, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42623. -/
noncomputable def v42623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 63 ⟨7, 122750, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42624. -/
noncomputable def v42624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 64 ⟨7, 122750, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42625. -/
noncomputable def v42625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 65 ⟨7, 122750, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42626. -/
noncomputable def v42626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 66 ⟨7, 122750, 6, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42627. -/
noncomputable def v42627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 67 ⟨7, 122750, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42628. -/
noncomputable def v42628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 68 ⟨7, 122750, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42629. -/
noncomputable def v42629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 69 ⟨7, 122750, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42630. -/
noncomputable def v42630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 70 ⟨7, 122750, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42631. -/
noncomputable def v42631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 71 ⟨7, 122750, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42632. -/
noncomputable def v42632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 72 ⟨7, 122750, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42633. -/
noncomputable def v42633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 73 ⟨7, 122750, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42634. -/
noncomputable def v42634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 74 ⟨7, 122750, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42635. -/
noncomputable def v42635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 75 ⟨7, 122750, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42636. -/
noncomputable def v42636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 76 ⟨7, 122750, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42637. -/
noncomputable def v42637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 77 ⟨7, 122750, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42638. -/
noncomputable def v42638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 78 ⟨7, 122750, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42639. -/
noncomputable def v42639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 79 ⟨7, 122750, 9, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42640. -/
noncomputable def v42640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 80 ⟨7, 122750, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42641. -/
noncomputable def v42641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 81 ⟨7, 122750, 9, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42642. -/
noncomputable def v42642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 82 ⟨7, 122750, 9, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42643. -/
noncomputable def v42643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 83 ⟨7, 122750, 9, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42644. -/
noncomputable def v42644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 84 ⟨7, 122750, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42645. -/
noncomputable def v42645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 85 ⟨7, 122750, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42646. -/
noncomputable def v42646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 86 ⟨7, 122750, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42647. -/
noncomputable def v42647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 87 ⟨7, 122750, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42648. -/
noncomputable def v42648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 88 ⟨7, 122750, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42649. -/
noncomputable def v42649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 89 ⟨7, 122750, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42650. -/
noncomputable def v42650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 90 ⟨7, 122750, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42651. -/
noncomputable def v42651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 91 ⟨7, 122750, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42652. -/
noncomputable def v42652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 92 ⟨7, 122750, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42653. -/
noncomputable def v42653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 93 ⟨7, 122750, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42654. -/
noncomputable def v42654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 94 ⟨7, 122750, 11, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42655. -/
noncomputable def v42655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 95 ⟨7, 122750, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42656. -/
noncomputable def v42656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 96 ⟨7, 122750, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42657. -/
noncomputable def v42657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 97 ⟨7, 122750, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42658. -/
noncomputable def v42658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 98 ⟨7, 122750, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42659. -/
noncomputable def v42659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 99 ⟨7, 122750, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42660. -/
noncomputable def v42660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 100 ⟨7, 122750, 14, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42661. -/
noncomputable def v42661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 101 ⟨7, 122750, 14, 16, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42662. -/
noncomputable def v42662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 102 ⟨7, 122750, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42663. -/
noncomputable def v42663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 103 ⟨7, 122750, 15, 16, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42664. -/
noncomputable def v42664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122750 group7_122750_valid 104 ⟨7, 122750, 16, 16, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 122751. -/
noncomputable def group7Mask122751 : List PatternKey := [⟨7, 122751, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 122751, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122751, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_122751_valid : ∀ k ∈ group7Mask122751, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (122751 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 42665. -/
noncomputable def v42665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 0 ⟨7, 122751, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42666. -/
noncomputable def v42666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 1 ⟨7, 122751, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42667. -/
noncomputable def v42667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 2 ⟨7, 122751, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42668. -/
noncomputable def v42668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 3 ⟨7, 122751, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42669. -/
noncomputable def v42669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 4 ⟨7, 122751, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42670. -/
noncomputable def v42670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 5 ⟨7, 122751, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42671. -/
noncomputable def v42671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 6 ⟨7, 122751, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42672. -/
noncomputable def v42672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 7 ⟨7, 122751, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42673. -/
noncomputable def v42673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 8 ⟨7, 122751, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42674. -/
noncomputable def v42674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 9 ⟨7, 122751, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42675. -/
noncomputable def v42675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 10 ⟨7, 122751, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42676. -/
noncomputable def v42676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 11 ⟨7, 122751, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42677. -/
noncomputable def v42677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 12 ⟨7, 122751, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42678. -/
noncomputable def v42678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 13 ⟨7, 122751, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42679. -/
noncomputable def v42679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 14 ⟨7, 122751, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42680. -/
noncomputable def v42680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 15 ⟨7, 122751, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42681. -/
noncomputable def v42681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 16 ⟨7, 122751, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42682. -/
noncomputable def v42682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 17 ⟨7, 122751, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42683. -/
noncomputable def v42683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 18 ⟨7, 122751, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42684. -/
noncomputable def v42684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 19 ⟨7, 122751, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42685. -/
noncomputable def v42685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 20 ⟨7, 122751, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42686. -/
noncomputable def v42686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 21 ⟨7, 122751, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42687. -/
noncomputable def v42687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 22 ⟨7, 122751, 1, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42688. -/
noncomputable def v42688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 23 ⟨7, 122751, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42689. -/
noncomputable def v42689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 24 ⟨7, 122751, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42690. -/
noncomputable def v42690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 25 ⟨7, 122751, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42691. -/
noncomputable def v42691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 26 ⟨7, 122751, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42692. -/
noncomputable def v42692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 27 ⟨7, 122751, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42693. -/
noncomputable def v42693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 28 ⟨7, 122751, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42694. -/
noncomputable def v42694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 29 ⟨7, 122751, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42695. -/
noncomputable def v42695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 30 ⟨7, 122751, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42696. -/
noncomputable def v42696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 31 ⟨7, 122751, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42697. -/
noncomputable def v42697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 32 ⟨7, 122751, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42698. -/
noncomputable def v42698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 33 ⟨7, 122751, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42699. -/
noncomputable def v42699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 34 ⟨7, 122751, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42700. -/
noncomputable def v42700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 35 ⟨7, 122751, 2, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42701. -/
noncomputable def v42701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 36 ⟨7, 122751, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42702. -/
noncomputable def v42702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 37 ⟨7, 122751, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42703. -/
noncomputable def v42703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 38 ⟨7, 122751, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42704. -/
noncomputable def v42704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 39 ⟨7, 122751, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42705. -/
noncomputable def v42705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 40 ⟨7, 122751, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42706. -/
noncomputable def v42706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 41 ⟨7, 122751, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42707. -/
noncomputable def v42707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 42 ⟨7, 122751, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42708. -/
noncomputable def v42708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 43 ⟨7, 122751, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42709. -/
noncomputable def v42709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 44 ⟨7, 122751, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42710. -/
noncomputable def v42710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 45 ⟨7, 122751, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42711. -/
noncomputable def v42711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 46 ⟨7, 122751, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42712. -/
noncomputable def v42712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 47 ⟨7, 122751, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42713. -/
noncomputable def v42713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 48 ⟨7, 122751, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42714. -/
noncomputable def v42714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 49 ⟨7, 122751, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42715. -/
noncomputable def v42715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 50 ⟨7, 122751, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42716. -/
noncomputable def v42716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 51 ⟨7, 122751, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42717. -/
noncomputable def v42717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 52 ⟨7, 122751, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42718. -/
noncomputable def v42718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 53 ⟨7, 122751, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42719. -/
noncomputable def v42719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 54 ⟨7, 122751, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42720. -/
noncomputable def v42720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 55 ⟨7, 122751, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42721. -/
noncomputable def v42721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 56 ⟨7, 122751, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42722. -/
noncomputable def v42722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 57 ⟨7, 122751, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42723. -/
noncomputable def v42723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 58 ⟨7, 122751, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42724. -/
noncomputable def v42724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 59 ⟨7, 122751, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42725. -/
noncomputable def v42725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 60 ⟨7, 122751, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42726. -/
noncomputable def v42726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 61 ⟨7, 122751, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42727. -/
noncomputable def v42727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 62 ⟨7, 122751, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42728. -/
noncomputable def v42728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 63 ⟨7, 122751, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42729. -/
noncomputable def v42729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 64 ⟨7, 122751, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42730. -/
noncomputable def v42730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 65 ⟨7, 122751, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42731. -/
noncomputable def v42731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 66 ⟨7, 122751, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42732. -/
noncomputable def v42732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 67 ⟨7, 122751, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42733. -/
noncomputable def v42733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 68 ⟨7, 122751, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42734. -/
noncomputable def v42734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 69 ⟨7, 122751, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42735. -/
noncomputable def v42735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 70 ⟨7, 122751, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42736. -/
noncomputable def v42736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 71 ⟨7, 122751, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42737. -/
noncomputable def v42737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 72 ⟨7, 122751, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42738. -/
noncomputable def v42738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 73 ⟨7, 122751, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42739. -/
noncomputable def v42739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 74 ⟨7, 122751, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42740. -/
noncomputable def v42740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 75 ⟨7, 122751, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42741. -/
noncomputable def v42741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 76 ⟨7, 122751, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42742. -/
noncomputable def v42742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 77 ⟨7, 122751, 6, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42743. -/
noncomputable def v42743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 78 ⟨7, 122751, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42744. -/
noncomputable def v42744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 79 ⟨7, 122751, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42745. -/
noncomputable def v42745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 80 ⟨7, 122751, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42746. -/
noncomputable def v42746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 81 ⟨7, 122751, 6, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42747. -/
noncomputable def v42747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 82 ⟨7, 122751, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42748. -/
noncomputable def v42748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 83 ⟨7, 122751, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42749. -/
noncomputable def v42749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 84 ⟨7, 122751, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42750. -/
noncomputable def v42750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 85 ⟨7, 122751, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42751. -/
noncomputable def v42751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 86 ⟨7, 122751, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42752. -/
noncomputable def v42752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 87 ⟨7, 122751, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42753. -/
noncomputable def v42753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 88 ⟨7, 122751, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42754. -/
noncomputable def v42754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 89 ⟨7, 122751, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42755. -/
noncomputable def v42755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 90 ⟨7, 122751, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42756. -/
noncomputable def v42756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 91 ⟨7, 122751, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42757. -/
noncomputable def v42757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 92 ⟨7, 122751, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42758. -/
noncomputable def v42758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 93 ⟨7, 122751, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42759. -/
noncomputable def v42759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 94 ⟨7, 122751, 9, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42760. -/
noncomputable def v42760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 95 ⟨7, 122751, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42761. -/
noncomputable def v42761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 96 ⟨7, 122751, 9, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42762. -/
noncomputable def v42762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 97 ⟨7, 122751, 9, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42763. -/
noncomputable def v42763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 98 ⟨7, 122751, 9, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42764. -/
noncomputable def v42764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 99 ⟨7, 122751, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42765. -/
noncomputable def v42765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 100 ⟨7, 122751, 10, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42766. -/
noncomputable def v42766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 101 ⟨7, 122751, 10, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42767. -/
noncomputable def v42767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 102 ⟨7, 122751, 10, 14, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42768. -/
noncomputable def v42768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 103 ⟨7, 122751, 10, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42769. -/
noncomputable def v42769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 104 ⟨7, 122751, 10, 16, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42770. -/
noncomputable def v42770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 105 ⟨7, 122751, 11, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42771. -/
noncomputable def v42771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 106 ⟨7, 122751, 11, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42772. -/
noncomputable def v42772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 107 ⟨7, 122751, 11, 14, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42773. -/
noncomputable def v42773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 108 ⟨7, 122751, 11, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42774. -/
noncomputable def v42774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 109 ⟨7, 122751, 11, 16, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42775. -/
noncomputable def v42775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 110 ⟨7, 122751, 12, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42776. -/
noncomputable def v42776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 111 ⟨7, 122751, 12, 14, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42777. -/
noncomputable def v42777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 112 ⟨7, 122751, 12, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42778. -/
noncomputable def v42778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 113 ⟨7, 122751, 12, 16, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42779. -/
noncomputable def v42779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 114 ⟨7, 122751, 14, 14, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42780. -/
noncomputable def v42780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 115 ⟨7, 122751, 14, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42781. -/
noncomputable def v42781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 116 ⟨7, 122751, 14, 16, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42782. -/
noncomputable def v42782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 117 ⟨7, 122751, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42783. -/
noncomputable def v42783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 118 ⟨7, 122751, 15, 16, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42784. -/
noncomputable def v42784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122751 group7_122751_valid 119 ⟨7, 122751, 16, 16, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 122878. -/
noncomputable def group7Mask122878 : List PatternKey := [⟨7, 122878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 122878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122878, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122878, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122878, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122878, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122878, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122878, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122878, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122878, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122878, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122878, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122878, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122878, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122878, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122878, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122878, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122878, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122878, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122878, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_122878_valid : ∀ k ∈ group7Mask122878, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (122878 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 42785. -/
noncomputable def v42785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 0 ⟨7, 122878, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42786. -/
noncomputable def v42786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 1 ⟨7, 122878, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42787. -/
noncomputable def v42787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 2 ⟨7, 122878, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42788. -/
noncomputable def v42788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 3 ⟨7, 122878, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42789. -/
noncomputable def v42789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 4 ⟨7, 122878, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42790. -/
noncomputable def v42790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 5 ⟨7, 122878, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42791. -/
noncomputable def v42791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 6 ⟨7, 122878, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42792. -/
noncomputable def v42792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 7 ⟨7, 122878, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42793. -/
noncomputable def v42793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 8 ⟨7, 122878, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42794. -/
noncomputable def v42794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 9 ⟨7, 122878, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42795. -/
noncomputable def v42795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 10 ⟨7, 122878, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42796. -/
noncomputable def v42796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 11 ⟨7, 122878, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42797. -/
noncomputable def v42797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 12 ⟨7, 122878, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42798. -/
noncomputable def v42798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 13 ⟨7, 122878, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42799. -/
noncomputable def v42799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 14 ⟨7, 122878, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42800. -/
noncomputable def v42800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 15 ⟨7, 122878, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42801. -/
noncomputable def v42801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 16 ⟨7, 122878, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42802. -/
noncomputable def v42802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 17 ⟨7, 122878, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42803. -/
noncomputable def v42803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 18 ⟨7, 122878, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42804. -/
noncomputable def v42804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 19 ⟨7, 122878, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42805. -/
noncomputable def v42805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 20 ⟨7, 122878, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42806. -/
noncomputable def v42806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 21 ⟨7, 122878, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42807. -/
noncomputable def v42807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 22 ⟨7, 122878, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42808. -/
noncomputable def v42808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 23 ⟨7, 122878, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42809. -/
noncomputable def v42809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 24 ⟨7, 122878, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42810. -/
noncomputable def v42810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 25 ⟨7, 122878, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42811. -/
noncomputable def v42811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 26 ⟨7, 122878, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42812. -/
noncomputable def v42812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 27 ⟨7, 122878, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42813. -/
noncomputable def v42813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 28 ⟨7, 122878, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42814. -/
noncomputable def v42814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 29 ⟨7, 122878, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42815. -/
noncomputable def v42815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 30 ⟨7, 122878, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42816. -/
noncomputable def v42816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 31 ⟨7, 122878, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42817. -/
noncomputable def v42817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 32 ⟨7, 122878, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42818. -/
noncomputable def v42818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 33 ⟨7, 122878, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42819. -/
noncomputable def v42819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 34 ⟨7, 122878, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42820. -/
noncomputable def v42820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 35 ⟨7, 122878, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42821. -/
noncomputable def v42821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 36 ⟨7, 122878, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42822. -/
noncomputable def v42822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 37 ⟨7, 122878, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42823. -/
noncomputable def v42823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 38 ⟨7, 122878, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42824. -/
noncomputable def v42824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122878 group7_122878_valid 39 ⟨7, 122878, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 122879. -/
noncomputable def group7Mask122879 : List PatternKey := [⟨7, 122879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 122879, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122879, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122879, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122879, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122879, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122879, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122879, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122879, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122879, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122879, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122879, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122879, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122879, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122879, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122879, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122879, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122879, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122879, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122879, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122879, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122879, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_122879_valid : ∀ k ∈ group7Mask122879, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (122879 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 42825. -/
noncomputable def v42825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 0 ⟨7, 122879, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42826. -/
noncomputable def v42826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 1 ⟨7, 122879, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42827. -/
noncomputable def v42827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 2 ⟨7, 122879, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42828. -/
noncomputable def v42828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 3 ⟨7, 122879, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42829. -/
noncomputable def v42829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 4 ⟨7, 122879, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42830. -/
noncomputable def v42830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 5 ⟨7, 122879, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42831. -/
noncomputable def v42831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 6 ⟨7, 122879, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42832. -/
noncomputable def v42832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 7 ⟨7, 122879, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42833. -/
noncomputable def v42833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 8 ⟨7, 122879, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42834. -/
noncomputable def v42834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 9 ⟨7, 122879, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42835. -/
noncomputable def v42835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 10 ⟨7, 122879, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42836. -/
noncomputable def v42836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 11 ⟨7, 122879, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42837. -/
noncomputable def v42837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 12 ⟨7, 122879, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42838. -/
noncomputable def v42838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 13 ⟨7, 122879, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42839. -/
noncomputable def v42839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 14 ⟨7, 122879, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42840. -/
noncomputable def v42840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 15 ⟨7, 122879, 1, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42841. -/
noncomputable def v42841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 16 ⟨7, 122879, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42842. -/
noncomputable def v42842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 17 ⟨7, 122879, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42843. -/
noncomputable def v42843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 18 ⟨7, 122879, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42844. -/
noncomputable def v42844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 19 ⟨7, 122879, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42845. -/
noncomputable def v42845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 20 ⟨7, 122879, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42846. -/
noncomputable def v42846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 21 ⟨7, 122879, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42847. -/
noncomputable def v42847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 22 ⟨7, 122879, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42848. -/
noncomputable def v42848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 23 ⟨7, 122879, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42849. -/
noncomputable def v42849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 24 ⟨7, 122879, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42850. -/
noncomputable def v42850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 25 ⟨7, 122879, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42851. -/
noncomputable def v42851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 26 ⟨7, 122879, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42852. -/
noncomputable def v42852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 27 ⟨7, 122879, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42853. -/
noncomputable def v42853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 28 ⟨7, 122879, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42854. -/
noncomputable def v42854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 29 ⟨7, 122879, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42855. -/
noncomputable def v42855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 30 ⟨7, 122879, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42856. -/
noncomputable def v42856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 31 ⟨7, 122879, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42857. -/
noncomputable def v42857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 32 ⟨7, 122879, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42858. -/
noncomputable def v42858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 33 ⟨7, 122879, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42859. -/
noncomputable def v42859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 34 ⟨7, 122879, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42860. -/
noncomputable def v42860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 35 ⟨7, 122879, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42861. -/
noncomputable def v42861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 36 ⟨7, 122879, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42862. -/
noncomputable def v42862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 37 ⟨7, 122879, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42863. -/
noncomputable def v42863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 38 ⟨7, 122879, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42864. -/
noncomputable def v42864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 39 ⟨7, 122879, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42865. -/
noncomputable def v42865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 40 ⟨7, 122879, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42866. -/
noncomputable def v42866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 41 ⟨7, 122879, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42867. -/
noncomputable def v42867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 42 ⟨7, 122879, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42868. -/
noncomputable def v42868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 43 ⟨7, 122879, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42869. -/
noncomputable def v42869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 44 ⟨7, 122879, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42870. -/
noncomputable def v42870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 45 ⟨7, 122879, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42871. -/
noncomputable def v42871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122879 group7_122879_valid 46 ⟨7, 122879, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 128831. -/
noncomputable def group7Mask128831 : List PatternKey := [⟨7, 128831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 128831, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128831, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128831, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128831, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128831, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128831, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128831, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128831, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128831, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128831, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128831, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128831, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128831, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128831, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128831, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128831, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128831, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128831, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128831, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128831, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128831, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128831, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_128831_valid : ∀ k ∈ group7Mask128831, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (128831 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 42872. -/
noncomputable def v42872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128831 group7_128831_valid 0 ⟨7, 128831, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42873. -/
noncomputable def v42873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128831 group7_128831_valid 1 ⟨7, 128831, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42874. -/
noncomputable def v42874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128831 group7_128831_valid 2 ⟨7, 128831, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42875. -/
noncomputable def v42875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128831 group7_128831_valid 3 ⟨7, 128831, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42876. -/
noncomputable def v42876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128831 group7_128831_valid 4 ⟨7, 128831, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42877. -/
noncomputable def v42877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128831 group7_128831_valid 5 ⟨7, 128831, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42878. -/
noncomputable def v42878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128831 group7_128831_valid 6 ⟨7, 128831, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42879. -/
noncomputable def v42879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128831 group7_128831_valid 7 ⟨7, 128831, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42880. -/
noncomputable def v42880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128831 group7_128831_valid 8 ⟨7, 128831, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42881. -/
noncomputable def v42881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128831 group7_128831_valid 9 ⟨7, 128831, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42882. -/
noncomputable def v42882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128831 group7_128831_valid 10 ⟨7, 128831, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42883. -/
noncomputable def v42883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128831 group7_128831_valid 11 ⟨7, 128831, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42884. -/
noncomputable def v42884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128831 group7_128831_valid 12 ⟨7, 128831, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42885. -/
noncomputable def v42885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128831 group7_128831_valid 13 ⟨7, 128831, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42886. -/
noncomputable def v42886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128831 group7_128831_valid 14 ⟨7, 128831, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42887. -/
noncomputable def v42887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128831 group7_128831_valid 15 ⟨7, 128831, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42888. -/
noncomputable def v42888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128831 group7_128831_valid 16 ⟨7, 128831, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42889. -/
noncomputable def v42889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128831 group7_128831_valid 17 ⟨7, 128831, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42890. -/
noncomputable def v42890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128831 group7_128831_valid 18 ⟨7, 128831, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42891. -/
noncomputable def v42891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128831 group7_128831_valid 19 ⟨7, 128831, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42892. -/
noncomputable def v42892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128831 group7_128831_valid 20 ⟨7, 128831, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42893. -/
noncomputable def v42893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128831 group7_128831_valid 21 ⟨7, 128831, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42894. -/
noncomputable def v42894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128831 group7_128831_valid 22 ⟨7, 128831, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 128891. -/
noncomputable def group7Mask128891 : List PatternKey := [⟨7, 128891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 128891, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128891, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128891, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128891, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128891, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128891, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128891, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128891, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128891, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128891, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128891, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128891, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128891, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_128891_valid : ∀ k ∈ group7Mask128891, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (128891 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 42895. -/
noncomputable def v42895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128891 group7_128891_valid 0 ⟨7, 128891, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42896. -/
noncomputable def v42896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128891 group7_128891_valid 1 ⟨7, 128891, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42897. -/
noncomputable def v42897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128891 group7_128891_valid 2 ⟨7, 128891, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42898. -/
noncomputable def v42898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128891 group7_128891_valid 3 ⟨7, 128891, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42899. -/
noncomputable def v42899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128891 group7_128891_valid 4 ⟨7, 128891, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42900. -/
noncomputable def v42900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128891 group7_128891_valid 5 ⟨7, 128891, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42901. -/
noncomputable def v42901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128891 group7_128891_valid 6 ⟨7, 128891, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42902. -/
noncomputable def v42902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128891 group7_128891_valid 7 ⟨7, 128891, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42903. -/
noncomputable def v42903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128891 group7_128891_valid 8 ⟨7, 128891, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42904. -/
noncomputable def v42904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128891 group7_128891_valid 9 ⟨7, 128891, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42905. -/
noncomputable def v42905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128891 group7_128891_valid 10 ⟨7, 128891, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42906. -/
noncomputable def v42906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128891 group7_128891_valid 11 ⟨7, 128891, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42907. -/
noncomputable def v42907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128891 group7_128891_valid 12 ⟨7, 128891, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42908. -/
noncomputable def v42908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128891 group7_128891_valid 13 ⟨7, 128891, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42909. -/
noncomputable def v42909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128891 group7_128891_valid 14 ⟨7, 128891, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42910. -/
noncomputable def v42910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128891 group7_128891_valid 15 ⟨7, 128891, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42911. -/
noncomputable def v42911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128891 group7_128891_valid 16 ⟨7, 128891, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42912. -/
noncomputable def v42912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128891 group7_128891_valid 17 ⟨7, 128891, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42913. -/
noncomputable def v42913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128891 group7_128891_valid 18 ⟨7, 128891, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42914. -/
noncomputable def v42914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128891 group7_128891_valid 19 ⟨7, 128891, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 128892. -/
noncomputable def group7Mask128892 : List PatternKey := [⟨7, 128892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 128892, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128892, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128892, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128892, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128892, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128892, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128892, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128892, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128892, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128892, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128892, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128892, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128892, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128892, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128892, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128892, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128892, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    128892, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_128892_valid : ∀ k ∈ group7Mask128892, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (128892 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 42915. -/
noncomputable def v42915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 0 ⟨7, 128892, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42916. -/
noncomputable def v42916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 1 ⟨7, 128892, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42917. -/
noncomputable def v42917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 2 ⟨7, 128892, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42918. -/
noncomputable def v42918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 3 ⟨7, 128892, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42919. -/
noncomputable def v42919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 4 ⟨7, 128892, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42920. -/
noncomputable def v42920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 5 ⟨7, 128892, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42921. -/
noncomputable def v42921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 6 ⟨7, 128892, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42922. -/
noncomputable def v42922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 7 ⟨7, 128892, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42923. -/
noncomputable def v42923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 8 ⟨7, 128892, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42924. -/
noncomputable def v42924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 9 ⟨7, 128892, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42925. -/
noncomputable def v42925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 10 ⟨7, 128892, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42926. -/
noncomputable def v42926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 11 ⟨7, 128892, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42927. -/
noncomputable def v42927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 12 ⟨7, 128892, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42928. -/
noncomputable def v42928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 13 ⟨7, 128892, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42929. -/
noncomputable def v42929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 14 ⟨7, 128892, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42930. -/
noncomputable def v42930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 15 ⟨7, 128892, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42931. -/
noncomputable def v42931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 16 ⟨7, 128892, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42932. -/
noncomputable def v42932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 17 ⟨7, 128892, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42933. -/
noncomputable def v42933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 18 ⟨7, 128892, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42934. -/
noncomputable def v42934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 19 ⟨7, 128892, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42935. -/
noncomputable def v42935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 20 ⟨7, 128892, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42936. -/
noncomputable def v42936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 21 ⟨7, 128892, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42937. -/
noncomputable def v42937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 22 ⟨7, 128892, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42938. -/
noncomputable def v42938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 23 ⟨7, 128892, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42939. -/
noncomputable def v42939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 24 ⟨7, 128892, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42940. -/
noncomputable def v42940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 25 ⟨7, 128892, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42941. -/
noncomputable def v42941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 26 ⟨7, 128892, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42942. -/
noncomputable def v42942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 27 ⟨7, 128892, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42943. -/
noncomputable def v42943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 28 ⟨7, 128892, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42944. -/
noncomputable def v42944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 29 ⟨7, 128892, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42945. -/
noncomputable def v42945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 30 ⟨7, 128892, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42946. -/
noncomputable def v42946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 31 ⟨7, 128892, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42947. -/
noncomputable def v42947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 32 ⟨7, 128892, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42948. -/
noncomputable def v42948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 33 ⟨7, 128892, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42949. -/
noncomputable def v42949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 34 ⟨7, 128892, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42950. -/
noncomputable def v42950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 35 ⟨7, 128892, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42951. -/
noncomputable def v42951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 36 ⟨7, 128892, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42952. -/
noncomputable def v42952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask128892 group7_128892_valid 37 ⟨7, 128892, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
end EN.Certificate.SharedKeys
