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
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0042486

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The canonical keys on 7 active vertices and adjacency mask 42430. -/
noncomputable def group7Mask42430 : List PatternKey := [⟨7, 42430, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42430, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42430, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42430, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42430, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42430,
    1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42430, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42430, 1, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42430, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42430, 2, 3, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42430, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42430, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 42430, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42430, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 42430, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42430, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42430, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42430, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42430,
    5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42430, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42430, 5, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42430, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42430, 7, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42430, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42430, 7, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42430, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42430, 10, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 42430, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42430, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 42430, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42430, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42430, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_42430_valid : ∀ k ∈ group7Mask42430, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42430 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 25238. -/
noncomputable def v25238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 0 ⟨7, 42430, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25239. -/
noncomputable def v25239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 1 ⟨7, 42430, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25240. -/
noncomputable def v25240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 2 ⟨7, 42430, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25241. -/
noncomputable def v25241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 3 ⟨7, 42430, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25242. -/
noncomputable def v25242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 4 ⟨7, 42430, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25243. -/
noncomputable def v25243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 5 ⟨7, 42430, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25244. -/
noncomputable def v25244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 6 ⟨7, 42430, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25245. -/
noncomputable def v25245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 7 ⟨7, 42430, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25246. -/
noncomputable def v25246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 8 ⟨7, 42430, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25247. -/
noncomputable def v25247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 9 ⟨7, 42430, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25248. -/
noncomputable def v25248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 10 ⟨7, 42430, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25249. -/
noncomputable def v25249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 11 ⟨7, 42430, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25250. -/
noncomputable def v25250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 12 ⟨7, 42430, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25251. -/
noncomputable def v25251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 13 ⟨7, 42430, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25252. -/
noncomputable def v25252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 14 ⟨7, 42430, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25253. -/
noncomputable def v25253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 15 ⟨7, 42430, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25254. -/
noncomputable def v25254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 16 ⟨7, 42430, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25255. -/
noncomputable def v25255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 17 ⟨7, 42430, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25256. -/
noncomputable def v25256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 18 ⟨7, 42430, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25257. -/
noncomputable def v25257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 19 ⟨7, 42430, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25258. -/
noncomputable def v25258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 20 ⟨7, 42430, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25259. -/
noncomputable def v25259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 21 ⟨7, 42430, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25260. -/
noncomputable def v25260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 22 ⟨7, 42430, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25261. -/
noncomputable def v25261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 23 ⟨7, 42430, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25262. -/
noncomputable def v25262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 24 ⟨7, 42430, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25263. -/
noncomputable def v25263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 25 ⟨7, 42430, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25264. -/
noncomputable def v25264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 26 ⟨7, 42430, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25265. -/
noncomputable def v25265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 27 ⟨7, 42430, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25266. -/
noncomputable def v25266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 28 ⟨7, 42430, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25267. -/
noncomputable def v25267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 29 ⟨7, 42430, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25268. -/
noncomputable def v25268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 30 ⟨7, 42430, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25269. -/
noncomputable def v25269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42430 group7_42430_valid 31 ⟨7, 42430, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 42431. -/
noncomputable def group7Mask42431 : List PatternKey := [⟨7, 42431, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42431, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42431, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431,
    0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 0, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 1, 2, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42431, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 42431, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 42431, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42431, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431,
    2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 2, 8, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 2, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42431, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42431, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 5, 10, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 42431, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42431, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42431, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431,
    7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 10,
    13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 13, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 15, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩]
theorem group7_42431_valid : ∀ k ∈ group7Mask42431, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42431 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 25270. -/
noncomputable def v25270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 0 ⟨7, 42431, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25271. -/
noncomputable def v25271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 1 ⟨7, 42431, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25272. -/
noncomputable def v25272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 2 ⟨7, 42431, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25273. -/
noncomputable def v25273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 3 ⟨7, 42431, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25274. -/
noncomputable def v25274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 4 ⟨7, 42431, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25275. -/
noncomputable def v25275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 5 ⟨7, 42431, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25276. -/
noncomputable def v25276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 6 ⟨7, 42431, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25277. -/
noncomputable def v25277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 7 ⟨7, 42431, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25278. -/
noncomputable def v25278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 8 ⟨7, 42431, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25279. -/
noncomputable def v25279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 9 ⟨7, 42431, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25280. -/
noncomputable def v25280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 10 ⟨7, 42431, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25281. -/
noncomputable def v25281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 11 ⟨7, 42431, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25282. -/
noncomputable def v25282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 12 ⟨7, 42431, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25283. -/
noncomputable def v25283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 13 ⟨7, 42431, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25284. -/
noncomputable def v25284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 14 ⟨7, 42431, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25285. -/
noncomputable def v25285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 15 ⟨7, 42431, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25286. -/
noncomputable def v25286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 16 ⟨7, 42431, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25287. -/
noncomputable def v25287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 17 ⟨7, 42431, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25288. -/
noncomputable def v25288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 18 ⟨7, 42431, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25289. -/
noncomputable def v25289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 19 ⟨7, 42431, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25290. -/
noncomputable def v25290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 20 ⟨7, 42431, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25291. -/
noncomputable def v25291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 21 ⟨7, 42431, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25292. -/
noncomputable def v25292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 22 ⟨7, 42431, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25293. -/
noncomputable def v25293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 23 ⟨7, 42431, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25294. -/
noncomputable def v25294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 24 ⟨7, 42431, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25295. -/
noncomputable def v25295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 25 ⟨7, 42431, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25296. -/
noncomputable def v25296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 26 ⟨7, 42431, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25297. -/
noncomputable def v25297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 27 ⟨7, 42431, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25298. -/
noncomputable def v25298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 28 ⟨7, 42431, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25299. -/
noncomputable def v25299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 29 ⟨7, 42431, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25300. -/
noncomputable def v25300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 30 ⟨7, 42431, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25301. -/
noncomputable def v25301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 31 ⟨7, 42431, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25302. -/
noncomputable def v25302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 32 ⟨7, 42431, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25303. -/
noncomputable def v25303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 33 ⟨7, 42431, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25304. -/
noncomputable def v25304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 34 ⟨7, 42431, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25305. -/
noncomputable def v25305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 35 ⟨7, 42431, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25306. -/
noncomputable def v25306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 36 ⟨7, 42431, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25307. -/
noncomputable def v25307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 37 ⟨7, 42431, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25308. -/
noncomputable def v25308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 38 ⟨7, 42431, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25309. -/
noncomputable def v25309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42431 group7_42431_valid 39 ⟨7, 42431, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 42478. -/
noncomputable def group7Mask42478 : List PatternKey := [⟨7, 42478, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42478, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42478, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42478, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42478, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42478,
    1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42478, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42478, 1, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42478, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42478, 2, 3, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42478, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42478, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 42478, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42478, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 42478, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42478, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42478, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42478, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42478,
    5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42478, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42478, 13,
    13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42478, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42478, 15, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_42478_valid : ∀ k ∈ group7Mask42478, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42478 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 25310. -/
noncomputable def v25310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42478 group7_42478_valid 0 ⟨7, 42478, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25311. -/
noncomputable def v25311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42478 group7_42478_valid 1 ⟨7, 42478, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25312. -/
noncomputable def v25312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42478 group7_42478_valid 2 ⟨7, 42478, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25313. -/
noncomputable def v25313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42478 group7_42478_valid 3 ⟨7, 42478, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25314. -/
noncomputable def v25314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42478 group7_42478_valid 4 ⟨7, 42478, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25315. -/
noncomputable def v25315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42478 group7_42478_valid 5 ⟨7, 42478, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25316. -/
noncomputable def v25316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42478 group7_42478_valid 6 ⟨7, 42478, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25317. -/
noncomputable def v25317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42478 group7_42478_valid 7 ⟨7, 42478, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25318. -/
noncomputable def v25318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42478 group7_42478_valid 8 ⟨7, 42478, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25319. -/
noncomputable def v25319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42478 group7_42478_valid 9 ⟨7, 42478, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25320. -/
noncomputable def v25320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42478 group7_42478_valid 10 ⟨7, 42478, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25321. -/
noncomputable def v25321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42478 group7_42478_valid 11 ⟨7, 42478, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25322. -/
noncomputable def v25322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42478 group7_42478_valid 12 ⟨7, 42478, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25323. -/
noncomputable def v25323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42478 group7_42478_valid 13 ⟨7, 42478, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25324. -/
noncomputable def v25324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42478 group7_42478_valid 14 ⟨7, 42478, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25325. -/
noncomputable def v25325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42478 group7_42478_valid 15 ⟨7, 42478, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25326. -/
noncomputable def v25326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42478 group7_42478_valid 16 ⟨7, 42478, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25327. -/
noncomputable def v25327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42478 group7_42478_valid 17 ⟨7, 42478, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25328. -/
noncomputable def v25328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42478 group7_42478_valid 18 ⟨7, 42478, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25329. -/
noncomputable def v25329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42478 group7_42478_valid 19 ⟨7, 42478, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25330. -/
noncomputable def v25330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42478 group7_42478_valid 20 ⟨7, 42478, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25331. -/
noncomputable def v25331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42478 group7_42478_valid 21 ⟨7, 42478, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25332. -/
noncomputable def v25332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42478 group7_42478_valid 22 ⟨7, 42478, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 42479. -/
noncomputable def group7Mask42479 : List PatternKey := [⟨7, 42479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42479, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42479, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42479, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42479, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42479,
    0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42479, 1, 2,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42479, 1, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42479, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42479, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42479, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42479, 1, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 42479, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42479, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42479, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42479, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42479,
    2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42479, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42479, 2, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42479, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42479, 5, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42479, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42479, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42479, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42479, 13, 13, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 42479, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42479, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_42479_valid : ∀ k ∈ group7Mask42479, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42479 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 25333. -/
noncomputable def v25333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42479 group7_42479_valid 0 ⟨7, 42479, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25334. -/
noncomputable def v25334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42479 group7_42479_valid 1 ⟨7, 42479, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25335. -/
noncomputable def v25335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42479 group7_42479_valid 2 ⟨7, 42479, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25336. -/
noncomputable def v25336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42479 group7_42479_valid 3 ⟨7, 42479, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25337. -/
noncomputable def v25337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42479 group7_42479_valid 4 ⟨7, 42479, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25338. -/
noncomputable def v25338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42479 group7_42479_valid 5 ⟨7, 42479, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25339. -/
noncomputable def v25339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42479 group7_42479_valid 6 ⟨7, 42479, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25340. -/
noncomputable def v25340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42479 group7_42479_valid 7 ⟨7, 42479, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25341. -/
noncomputable def v25341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42479 group7_42479_valid 8 ⟨7, 42479, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25342. -/
noncomputable def v25342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42479 group7_42479_valid 9 ⟨7, 42479, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25343. -/
noncomputable def v25343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42479 group7_42479_valid 10 ⟨7, 42479, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25344. -/
noncomputable def v25344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42479 group7_42479_valid 11 ⟨7, 42479, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25345. -/
noncomputable def v25345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42479 group7_42479_valid 12 ⟨7, 42479, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25346. -/
noncomputable def v25346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42479 group7_42479_valid 13 ⟨7, 42479, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25347. -/
noncomputable def v25347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42479 group7_42479_valid 14 ⟨7, 42479, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25348. -/
noncomputable def v25348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42479 group7_42479_valid 15 ⟨7, 42479, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25349. -/
noncomputable def v25349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42479 group7_42479_valid 16 ⟨7, 42479, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25350. -/
noncomputable def v25350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42479 group7_42479_valid 17 ⟨7, 42479, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25351. -/
noncomputable def v25351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42479 group7_42479_valid 18 ⟨7, 42479, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25352. -/
noncomputable def v25352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42479 group7_42479_valid 19 ⟨7, 42479, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25353. -/
noncomputable def v25353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42479 group7_42479_valid 20 ⟨7, 42479, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25354. -/
noncomputable def v25354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42479 group7_42479_valid 21 ⟨7, 42479, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25355. -/
noncomputable def v25355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42479 group7_42479_valid 22 ⟨7, 42479, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25356. -/
noncomputable def v25356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42479 group7_42479_valid 23 ⟨7, 42479, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25357. -/
noncomputable def v25357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42479 group7_42479_valid 24 ⟨7, 42479, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25358. -/
noncomputable def v25358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42479 group7_42479_valid 25 ⟨7, 42479, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25359. -/
noncomputable def v25359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42479 group7_42479_valid 26 ⟨7, 42479, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25360. -/
noncomputable def v25360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42479 group7_42479_valid 27 ⟨7, 42479, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25361. -/
noncomputable def v25361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42479 group7_42479_valid 28 ⟨7, 42479, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25362. -/
noncomputable def v25362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486
    EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486_valid 0 ⟨7, 42486, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25363. -/
noncomputable def v25363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486
    EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486_valid 1 ⟨7, 42486, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25364. -/
noncomputable def v25364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486
    EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486_valid 2 ⟨7, 42486, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25365. -/
noncomputable def v25365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486
    EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486_valid 3 ⟨7, 42486, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25366. -/
noncomputable def v25366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486
    EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486_valid 4 ⟨7, 42486, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25367. -/
noncomputable def v25367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486
    EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486_valid 5 ⟨7, 42486, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25368. -/
noncomputable def v25368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486
    EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486_valid 6 ⟨7, 42486, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25369. -/
noncomputable def v25369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486
    EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486_valid 7 ⟨7, 42486, 1, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25370. -/
noncomputable def v25370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486
    EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486_valid 8 ⟨7, 42486, 1, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25371. -/
noncomputable def v25371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486
    EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486_valid 9 ⟨7, 42486, 1, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25372. -/
noncomputable def v25372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486
    EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486_valid 10 ⟨7, 42486, 2, 2, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25373. -/
noncomputable def v25373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486
    EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486_valid 11 ⟨7, 42486, 2, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25374. -/
noncomputable def v25374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486
    EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486_valid 12 ⟨7, 42486, 2, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25375. -/
noncomputable def v25375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486
    EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486_valid 13 ⟨7, 42486, 2, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25376. -/
noncomputable def v25376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486
    EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486_valid 14 ⟨7, 42486, 2, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25377. -/
noncomputable def v25377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486
    EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486_valid 15 ⟨7, 42486, 2, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25378. -/
noncomputable def v25378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486
    EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486_valid 16 ⟨7, 42486, 2, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25379. -/
noncomputable def v25379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486
    EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486_valid 17 ⟨7, 42486, 2, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25380. -/
noncomputable def v25380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486
    EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486_valid 18 ⟨7, 42486, 4, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25381. -/
noncomputable def v25381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486
    EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486_valid 19 ⟨7, 42486, 4, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25382. -/
noncomputable def v25382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486
    EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486_valid 20 ⟨7, 42486, 4, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25383. -/
noncomputable def v25383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486
    EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486_valid 21 ⟨7, 42486, 4, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25384. -/
noncomputable def v25384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486
    EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486_valid 22 ⟨7, 42486, 4, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25385. -/
noncomputable def v25385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486
    EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486_valid 23 ⟨7, 42486, 4, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25386. -/
noncomputable def v25386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486
    EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486_valid 24 ⟨7, 42486, 5, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25387. -/
noncomputable def v25387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486
    EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486_valid 25 ⟨7, 42486, 5, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25388. -/
noncomputable def v25388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486
    EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486_valid 26 ⟨7, 42486, 5, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25389. -/
noncomputable def v25389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486
    EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486_valid 27 ⟨7, 42486, 5, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25390. -/
noncomputable def v25390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486
    EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486_valid 28 ⟨7, 42486, 13, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25391. -/
noncomputable def v25391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486
    EN.Certificate.ReplayTargetKeys.Mask0042486.keys42486_valid 29 ⟨7, 42486, 13, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 42487. -/
noncomputable def group7Mask42487 : List PatternKey := [⟨7, 42487, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42487, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42487, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42487, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42487, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42487,
    0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42487, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42487, 1, 2,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42487, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42487, 1, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42487, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42487, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 42487, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42487, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 42487, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42487, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42487, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42487, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42487,
    2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42487, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42487, 2, 8, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42487, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42487, 2, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42487, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42487, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42487, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42487, 4, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 42487, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42487, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42487, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42487, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42487,
    5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42487, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42487, 5, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42487, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42487, 13, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩]
theorem group7_42487_valid : ∀ k ∈ group7Mask42487, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42487 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 25392. -/
noncomputable def v25392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 0 ⟨7, 42487, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25393. -/
noncomputable def v25393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 1 ⟨7, 42487, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25394. -/
noncomputable def v25394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 2 ⟨7, 42487, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25395. -/
noncomputable def v25395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 3 ⟨7, 42487, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25396. -/
noncomputable def v25396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 4 ⟨7, 42487, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25397. -/
noncomputable def v25397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 5 ⟨7, 42487, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25398. -/
noncomputable def v25398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 6 ⟨7, 42487, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25399. -/
noncomputable def v25399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 7 ⟨7, 42487, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25400. -/
noncomputable def v25400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 8 ⟨7, 42487, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25401. -/
noncomputable def v25401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 9 ⟨7, 42487, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25402. -/
noncomputable def v25402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 10 ⟨7, 42487, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25403. -/
noncomputable def v25403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 11 ⟨7, 42487, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25404. -/
noncomputable def v25404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 12 ⟨7, 42487, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25405. -/
noncomputable def v25405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 13 ⟨7, 42487, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25406. -/
noncomputable def v25406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 14 ⟨7, 42487, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25407. -/
noncomputable def v25407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 15 ⟨7, 42487, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25408. -/
noncomputable def v25408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 16 ⟨7, 42487, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25409. -/
noncomputable def v25409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 17 ⟨7, 42487, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25410. -/
noncomputable def v25410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 18 ⟨7, 42487, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25411. -/
noncomputable def v25411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 19 ⟨7, 42487, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25412. -/
noncomputable def v25412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 20 ⟨7, 42487, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25413. -/
noncomputable def v25413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 21 ⟨7, 42487, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25414. -/
noncomputable def v25414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 22 ⟨7, 42487, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25415. -/
noncomputable def v25415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 23 ⟨7, 42487, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25416. -/
noncomputable def v25416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 24 ⟨7, 42487, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25417. -/
noncomputable def v25417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 25 ⟨7, 42487, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25418. -/
noncomputable def v25418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 26 ⟨7, 42487, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25419. -/
noncomputable def v25419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 27 ⟨7, 42487, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25420. -/
noncomputable def v25420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 28 ⟨7, 42487, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25421. -/
noncomputable def v25421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 29 ⟨7, 42487, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25422. -/
noncomputable def v25422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 30 ⟨7, 42487, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25423. -/
noncomputable def v25423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 31 ⟨7, 42487, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25424. -/
noncomputable def v25424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 32 ⟨7, 42487, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25425. -/
noncomputable def v25425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 33 ⟨7, 42487, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25426. -/
noncomputable def v25426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 34 ⟨7, 42487, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25427. -/
noncomputable def v25427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42487 group7_42487_valid 35 ⟨7, 42487, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 42492. -/
noncomputable def group7Mask42492 : List PatternKey := [⟨7, 42492, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42492, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42492, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42492, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42492, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42492,
    2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42492, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42492, 2, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42492, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42492, 2, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 42492, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42492, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42492, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42492, 4, 10, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 42492, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42492, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42492, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42492, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42492, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42492, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42492,
    13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42492, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42492, 15,
    15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_42492_valid : ∀ k ∈ group7Mask42492, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42492 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 25428. -/
noncomputable def v25428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42492 group7_42492_valid 0 ⟨7, 42492, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25429. -/
noncomputable def v25429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42492 group7_42492_valid 1 ⟨7, 42492, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25430. -/
noncomputable def v25430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42492 group7_42492_valid 2 ⟨7, 42492, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25431. -/
noncomputable def v25431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42492 group7_42492_valid 3 ⟨7, 42492, 2, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25432. -/
noncomputable def v25432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42492 group7_42492_valid 4 ⟨7, 42492, 2, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25433. -/
noncomputable def v25433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42492 group7_42492_valid 5 ⟨7, 42492, 2, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25434. -/
noncomputable def v25434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42492 group7_42492_valid 6 ⟨7, 42492, 2, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25435. -/
noncomputable def v25435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42492 group7_42492_valid 7 ⟨7, 42492, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25436. -/
noncomputable def v25436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42492 group7_42492_valid 8 ⟨7, 42492, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25437. -/
noncomputable def v25437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42492 group7_42492_valid 9 ⟨7, 42492, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25438. -/
noncomputable def v25438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42492 group7_42492_valid 10 ⟨7, 42492, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25439. -/
noncomputable def v25439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42492 group7_42492_valid 11 ⟨7, 42492, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25440. -/
noncomputable def v25440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42492 group7_42492_valid 12 ⟨7, 42492, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25441. -/
noncomputable def v25441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42492 group7_42492_valid 13 ⟨7, 42492, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25442. -/
noncomputable def v25442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42492 group7_42492_valid 14 ⟨7, 42492, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25443. -/
noncomputable def v25443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42492 group7_42492_valid 15 ⟨7, 42492, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25444. -/
noncomputable def v25444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42492 group7_42492_valid 16 ⟨7, 42492, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25445. -/
noncomputable def v25445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42492 group7_42492_valid 17 ⟨7, 42492, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25446. -/
noncomputable def v25446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42492 group7_42492_valid 18 ⟨7, 42492, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25447. -/
noncomputable def v25447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42492 group7_42492_valid 19 ⟨7, 42492, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25448. -/
noncomputable def v25448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42492 group7_42492_valid 20 ⟨7, 42492, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25449. -/
noncomputable def v25449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42492 group7_42492_valid 21 ⟨7, 42492, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25450. -/
noncomputable def v25450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42492 group7_42492_valid 22 ⟨7, 42492, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 42493. -/
noncomputable def group7Mask42493 : List PatternKey := [⟨7, 42493, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42493, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42493, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42493, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42493, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42493,
    0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42493, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42493, 2, 3,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42493, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42493, 2, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42493, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42493, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 42493, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42493, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 42493, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42493, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42493, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42493, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42493,
    4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42493, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42493, 4, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42493, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42493, 5, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42493, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42493, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42493, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42493, 13, 13, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 42493, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42493, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_42493_valid : ∀ k ∈ group7Mask42493, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42493 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 25451. -/
noncomputable def v25451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42493 group7_42493_valid 0 ⟨7, 42493, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25452. -/
noncomputable def v25452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42493 group7_42493_valid 1 ⟨7, 42493, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25453. -/
noncomputable def v25453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42493 group7_42493_valid 2 ⟨7, 42493, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25454. -/
noncomputable def v25454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42493 group7_42493_valid 3 ⟨7, 42493, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25455. -/
noncomputable def v25455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42493 group7_42493_valid 4 ⟨7, 42493, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25456. -/
noncomputable def v25456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42493 group7_42493_valid 5 ⟨7, 42493, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25457. -/
noncomputable def v25457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42493 group7_42493_valid 6 ⟨7, 42493, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25458. -/
noncomputable def v25458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42493 group7_42493_valid 7 ⟨7, 42493, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25459. -/
noncomputable def v25459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42493 group7_42493_valid 8 ⟨7, 42493, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25460. -/
noncomputable def v25460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42493 group7_42493_valid 9 ⟨7, 42493, 2, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25461. -/
noncomputable def v25461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42493 group7_42493_valid 10 ⟨7, 42493, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25462. -/
noncomputable def v25462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42493 group7_42493_valid 11 ⟨7, 42493, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25463. -/
noncomputable def v25463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42493 group7_42493_valid 12 ⟨7, 42493, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25464. -/
noncomputable def v25464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42493 group7_42493_valid 13 ⟨7, 42493, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25465. -/
noncomputable def v25465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42493 group7_42493_valid 14 ⟨7, 42493, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25466. -/
noncomputable def v25466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42493 group7_42493_valid 15 ⟨7, 42493, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25467. -/
noncomputable def v25467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42493 group7_42493_valid 16 ⟨7, 42493, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25468. -/
noncomputable def v25468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42493 group7_42493_valid 17 ⟨7, 42493, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25469. -/
noncomputable def v25469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42493 group7_42493_valid 18 ⟨7, 42493, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25470. -/
noncomputable def v25470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42493 group7_42493_valid 19 ⟨7, 42493, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25471. -/
noncomputable def v25471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42493 group7_42493_valid 20 ⟨7, 42493, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25472. -/
noncomputable def v25472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42493 group7_42493_valid 21 ⟨7, 42493, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25473. -/
noncomputable def v25473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42493 group7_42493_valid 22 ⟨7, 42493, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25474. -/
noncomputable def v25474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42493 group7_42493_valid 23 ⟨7, 42493, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25475. -/
noncomputable def v25475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42493 group7_42493_valid 24 ⟨7, 42493, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25476. -/
noncomputable def v25476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42493 group7_42493_valid 25 ⟨7, 42493, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25477. -/
noncomputable def v25477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42493 group7_42493_valid 26 ⟨7, 42493, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25478. -/
noncomputable def v25478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42493 group7_42493_valid 27 ⟨7, 42493, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25479. -/
noncomputable def v25479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42493 group7_42493_valid 28 ⟨7, 42493, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 42494. -/
noncomputable def group7Mask42494 : List PatternKey := [⟨7, 42494, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42494, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42494, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494,
    1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 1, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 2, 2, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42494, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 42494, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 42494, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42494, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494,
    2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 4, 5,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 4, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42494, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42494, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 42494, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42494, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494,
    5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 6, 7,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 6, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 7, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 42494, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 42494, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 7, 15, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 42494, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42494, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42494, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_42494_valid : ∀ k ∈ group7Mask42494, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42494 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 25480. -/
noncomputable def v25480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 0 ⟨7, 42494, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25481. -/
noncomputable def v25481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 1 ⟨7, 42494, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25482. -/
noncomputable def v25482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 2 ⟨7, 42494, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25483. -/
noncomputable def v25483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 3 ⟨7, 42494, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25484. -/
noncomputable def v25484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 4 ⟨7, 42494, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25485. -/
noncomputable def v25485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 5 ⟨7, 42494, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25486. -/
noncomputable def v25486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 6 ⟨7, 42494, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25487. -/
noncomputable def v25487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 7 ⟨7, 42494, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25488. -/
noncomputable def v25488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 8 ⟨7, 42494, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25489. -/
noncomputable def v25489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 9 ⟨7, 42494, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25490. -/
noncomputable def v25490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 10 ⟨7, 42494, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25491. -/
noncomputable def v25491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 11 ⟨7, 42494, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25492. -/
noncomputable def v25492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 12 ⟨7, 42494, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25493. -/
noncomputable def v25493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 13 ⟨7, 42494, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25494. -/
noncomputable def v25494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 14 ⟨7, 42494, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25495. -/
noncomputable def v25495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 15 ⟨7, 42494, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25496. -/
noncomputable def v25496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 16 ⟨7, 42494, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25497. -/
noncomputable def v25497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 17 ⟨7, 42494, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25498. -/
noncomputable def v25498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 18 ⟨7, 42494, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25499. -/
noncomputable def v25499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 19 ⟨7, 42494, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25500. -/
noncomputable def v25500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 20 ⟨7, 42494, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25501. -/
noncomputable def v25501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 21 ⟨7, 42494, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25502. -/
noncomputable def v25502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 22 ⟨7, 42494, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25503. -/
noncomputable def v25503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 23 ⟨7, 42494, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25504. -/
noncomputable def v25504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 24 ⟨7, 42494, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25505. -/
noncomputable def v25505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 25 ⟨7, 42494, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25506. -/
noncomputable def v25506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 26 ⟨7, 42494, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25507. -/
noncomputable def v25507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 27 ⟨7, 42494, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25508. -/
noncomputable def v25508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 28 ⟨7, 42494, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25509. -/
noncomputable def v25509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 29 ⟨7, 42494, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25510. -/
noncomputable def v25510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 30 ⟨7, 42494, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25511. -/
noncomputable def v25511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 31 ⟨7, 42494, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25512. -/
noncomputable def v25512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 32 ⟨7, 42494, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25513. -/
noncomputable def v25513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 33 ⟨7, 42494, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25514. -/
noncomputable def v25514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 34 ⟨7, 42494, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25515. -/
noncomputable def v25515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 35 ⟨7, 42494, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25516. -/
noncomputable def v25516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 36 ⟨7, 42494, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25517. -/
noncomputable def v25517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 37 ⟨7, 42494, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25518. -/
noncomputable def v25518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 38 ⟨7, 42494, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25519. -/
noncomputable def v25519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 39 ⟨7, 42494, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25520. -/
noncomputable def v25520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 40 ⟨7, 42494, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25521. -/
noncomputable def v25521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 41 ⟨7, 42494, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25522. -/
noncomputable def v25522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 42 ⟨7, 42494, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25523. -/
noncomputable def v25523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 43 ⟨7, 42494, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25524. -/
noncomputable def v25524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 44 ⟨7, 42494, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25525. -/
noncomputable def v25525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 45 ⟨7, 42494, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25526. -/
noncomputable def v25526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 46 ⟨7, 42494, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25527. -/
noncomputable def v25527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42494 group7_42494_valid 47 ⟨7, 42494, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 42495. -/
noncomputable def group7Mask42495 : List PatternKey := [⟨7, 42495, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42495, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42495, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495,
    0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 0, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 0, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42495, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 42495, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42495, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495,
    1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 2, 3,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 2, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42495, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 42495, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 42495, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42495, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495,
    4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 4, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 4, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42495, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 5, 10, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 42495, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42495, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42495, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495,
    6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 7, 8,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 7, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 10, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 42495, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42495, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_42495_valid : ∀ k ∈ group7Mask42495, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42495 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 25528. -/
noncomputable def v25528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 0 ⟨7, 42495, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25529. -/
noncomputable def v25529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 1 ⟨7, 42495, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25530. -/
noncomputable def v25530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 2 ⟨7, 42495, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25531. -/
noncomputable def v25531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 3 ⟨7, 42495, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25532. -/
noncomputable def v25532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 4 ⟨7, 42495, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25533. -/
noncomputable def v25533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 5 ⟨7, 42495, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25534. -/
noncomputable def v25534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 6 ⟨7, 42495, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25535. -/
noncomputable def v25535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 7 ⟨7, 42495, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25536. -/
noncomputable def v25536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 8 ⟨7, 42495, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25537. -/
noncomputable def v25537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 9 ⟨7, 42495, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25538. -/
noncomputable def v25538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 10 ⟨7, 42495, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25539. -/
noncomputable def v25539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 11 ⟨7, 42495, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25540. -/
noncomputable def v25540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 12 ⟨7, 42495, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25541. -/
noncomputable def v25541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 13 ⟨7, 42495, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25542. -/
noncomputable def v25542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 14 ⟨7, 42495, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25543. -/
noncomputable def v25543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 15 ⟨7, 42495, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25544. -/
noncomputable def v25544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 16 ⟨7, 42495, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25545. -/
noncomputable def v25545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 17 ⟨7, 42495, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25546. -/
noncomputable def v25546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 18 ⟨7, 42495, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25547. -/
noncomputable def v25547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 19 ⟨7, 42495, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25548. -/
noncomputable def v25548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 20 ⟨7, 42495, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25549. -/
noncomputable def v25549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 21 ⟨7, 42495, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25550. -/
noncomputable def v25550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 22 ⟨7, 42495, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25551. -/
noncomputable def v25551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 23 ⟨7, 42495, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25552. -/
noncomputable def v25552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 24 ⟨7, 42495, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25553. -/
noncomputable def v25553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 25 ⟨7, 42495, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25554. -/
noncomputable def v25554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 26 ⟨7, 42495, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25555. -/
noncomputable def v25555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 27 ⟨7, 42495, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25556. -/
noncomputable def v25556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 28 ⟨7, 42495, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25557. -/
noncomputable def v25557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 29 ⟨7, 42495, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25558. -/
noncomputable def v25558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 30 ⟨7, 42495, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25559. -/
noncomputable def v25559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 31 ⟨7, 42495, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25560. -/
noncomputable def v25560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 32 ⟨7, 42495, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25561. -/
noncomputable def v25561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 33 ⟨7, 42495, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25562. -/
noncomputable def v25562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 34 ⟨7, 42495, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25563. -/
noncomputable def v25563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 35 ⟨7, 42495, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25564. -/
noncomputable def v25564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 36 ⟨7, 42495, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25565. -/
noncomputable def v25565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 37 ⟨7, 42495, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25566. -/
noncomputable def v25566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 38 ⟨7, 42495, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25567. -/
noncomputable def v25567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 39 ⟨7, 42495, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25568. -/
noncomputable def v25568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 40 ⟨7, 42495, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25569. -/
noncomputable def v25569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 41 ⟨7, 42495, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25570. -/
noncomputable def v25570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 42 ⟨7, 42495, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25571. -/
noncomputable def v25571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 43 ⟨7, 42495, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25572. -/
noncomputable def v25572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 44 ⟨7, 42495, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25573. -/
noncomputable def v25573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 45 ⟨7, 42495, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25574. -/
noncomputable def v25574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 46 ⟨7, 42495, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25575. -/
noncomputable def v25575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 47 ⟨7, 42495, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25576. -/
noncomputable def v25576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 48 ⟨7, 42495, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25577. -/
noncomputable def v25577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 49 ⟨7, 42495, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25578. -/
noncomputable def v25578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 50 ⟨7, 42495, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25579. -/
noncomputable def v25579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 51 ⟨7, 42495, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25580. -/
noncomputable def v25580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 52 ⟨7, 42495, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25581. -/
noncomputable def v25581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 53 ⟨7, 42495, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25582. -/
noncomputable def v25582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 54 ⟨7, 42495, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25583. -/
noncomputable def v25583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 55 ⟨7, 42495, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25584. -/
noncomputable def v25584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 56 ⟨7, 42495, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25585. -/
noncomputable def v25585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42495 group7_42495_valid 57 ⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 43006. -/
noncomputable def group7Mask43006 : List PatternKey := [⟨7, 43006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 43006, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43006, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43006, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43006, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43006,
    1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43006, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43006, 1, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43006, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43006, 1, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 43006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43006, 5, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 43006, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43006, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 43006, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_43006_valid : ∀ k ∈ group7Mask43006, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (43006 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 25586. -/
noncomputable def v25586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43006 group7_43006_valid 0 ⟨7, 43006, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25587. -/
noncomputable def v25587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43006 group7_43006_valid 1 ⟨7, 43006, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25588. -/
noncomputable def v25588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43006 group7_43006_valid 2 ⟨7, 43006, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25589. -/
noncomputable def v25589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43006 group7_43006_valid 3 ⟨7, 43006, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25590. -/
noncomputable def v25590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43006 group7_43006_valid 4 ⟨7, 43006, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25591. -/
noncomputable def v25591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43006 group7_43006_valid 5 ⟨7, 43006, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25592. -/
noncomputable def v25592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43006 group7_43006_valid 6 ⟨7, 43006, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25593. -/
noncomputable def v25593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43006 group7_43006_valid 7 ⟨7, 43006, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25594. -/
noncomputable def v25594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43006 group7_43006_valid 8 ⟨7, 43006, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25595. -/
noncomputable def v25595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43006 group7_43006_valid 9 ⟨7, 43006, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25596. -/
noncomputable def v25596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43006 group7_43006_valid 10 ⟨7, 43006, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25597. -/
noncomputable def v25597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43006 group7_43006_valid 11 ⟨7, 43006, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25598. -/
noncomputable def v25598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43006 group7_43006_valid 12 ⟨7, 43006, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25599. -/
noncomputable def v25599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43006 group7_43006_valid 13 ⟨7, 43006, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25600. -/
noncomputable def v25600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43006 group7_43006_valid 14 ⟨7, 43006, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 43007. -/
noncomputable def group7Mask43007 : List PatternKey := [⟨7, 43007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 43007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43007, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43007, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43007,
    1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43007, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43007, 1, 5, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43007, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43007, 1, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 43007, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43007, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 43007, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43007, 1, 15, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 43007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43007, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43007, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43007, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_43007_valid : ∀ k ∈ group7Mask43007, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (43007 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 25601. -/
noncomputable def v25601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43007 group7_43007_valid 0 ⟨7, 43007, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25602. -/
noncomputable def v25602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43007 group7_43007_valid 1 ⟨7, 43007, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25603. -/
noncomputable def v25603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43007 group7_43007_valid 2 ⟨7, 43007, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25604. -/
noncomputable def v25604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43007 group7_43007_valid 3 ⟨7, 43007, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25605. -/
noncomputable def v25605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43007 group7_43007_valid 4 ⟨7, 43007, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25606. -/
noncomputable def v25606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43007 group7_43007_valid 5 ⟨7, 43007, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25607. -/
noncomputable def v25607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43007 group7_43007_valid 6 ⟨7, 43007, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25608. -/
noncomputable def v25608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43007 group7_43007_valid 7 ⟨7, 43007, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25609. -/
noncomputable def v25609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43007 group7_43007_valid 8 ⟨7, 43007, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25610. -/
noncomputable def v25610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43007 group7_43007_valid 9 ⟨7, 43007, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25611. -/
noncomputable def v25611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43007 group7_43007_valid 10 ⟨7, 43007, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25612. -/
noncomputable def v25612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43007 group7_43007_valid 11 ⟨7, 43007, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25613. -/
noncomputable def v25613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43007 group7_43007_valid 12 ⟨7, 43007, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25614. -/
noncomputable def v25614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43007 group7_43007_valid 13 ⟨7, 43007, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25615. -/
noncomputable def v25615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43007 group7_43007_valid 14 ⟨7, 43007, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25616. -/
noncomputable def v25616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43007 group7_43007_valid 15 ⟨7, 43007, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25617. -/
noncomputable def v25617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43007 group7_43007_valid 16 ⟨7, 43007, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25618. -/
noncomputable def v25618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43007 group7_43007_valid 17 ⟨7, 43007, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25619. -/
noncomputable def v25619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43007 group7_43007_valid 18 ⟨7, 43007, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 43814. -/
noncomputable def group7Mask43814 : List PatternKey := [⟨7, 43814, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 43814, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43814, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43814, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43814, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43814,
    1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43814, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43814, 1, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43814, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43814, 5, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43814, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43814, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43814, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43814, 8, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 43814, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43814, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43814, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43814, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43814, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43814, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43814, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_43814_valid : ∀ k ∈ group7Mask43814, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (43814 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 25620. -/
noncomputable def v25620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43814 group7_43814_valid 0 ⟨7, 43814, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25621. -/
noncomputable def v25621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43814 group7_43814_valid 1 ⟨7, 43814, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25622. -/
noncomputable def v25622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43814 group7_43814_valid 2 ⟨7, 43814, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25623. -/
noncomputable def v25623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43814 group7_43814_valid 3 ⟨7, 43814, 1, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25624. -/
noncomputable def v25624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43814 group7_43814_valid 4 ⟨7, 43814, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25625. -/
noncomputable def v25625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43814 group7_43814_valid 5 ⟨7, 43814, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25626. -/
noncomputable def v25626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43814 group7_43814_valid 6 ⟨7, 43814, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25627. -/
noncomputable def v25627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43814 group7_43814_valid 7 ⟨7, 43814, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25628. -/
noncomputable def v25628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43814 group7_43814_valid 8 ⟨7, 43814, 5, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25629. -/
noncomputable def v25629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43814 group7_43814_valid 9 ⟨7, 43814, 5, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25630. -/
noncomputable def v25630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43814 group7_43814_valid 10 ⟨7, 43814, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25631. -/
noncomputable def v25631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43814 group7_43814_valid 11 ⟨7, 43814, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25632. -/
noncomputable def v25632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43814 group7_43814_valid 12 ⟨7, 43814, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25633. -/
noncomputable def v25633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43814 group7_43814_valid 13 ⟨7, 43814, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25634. -/
noncomputable def v25634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43814 group7_43814_valid 14 ⟨7, 43814, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25635. -/
noncomputable def v25635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43814 group7_43814_valid 15 ⟨7, 43814, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25636. -/
noncomputable def v25636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43814 group7_43814_valid 16 ⟨7, 43814, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25637. -/
noncomputable def v25637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43814 group7_43814_valid 17 ⟨7, 43814, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25638. -/
noncomputable def v25638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43814 group7_43814_valid 18 ⟨7, 43814, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25639. -/
noncomputable def v25639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43814 group7_43814_valid 19 ⟨7, 43814, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25640. -/
noncomputable def v25640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43814 group7_43814_valid 20 ⟨7, 43814, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 43815. -/
noncomputable def group7Mask43815 : List PatternKey := [⟨7, 43815, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 43815, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43815, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43815, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43815, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43815,
    0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43815, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43815, 1, 2,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43815, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43815, 1, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43815, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43815, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43815, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43815, 1, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 43815, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43815, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43815, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43815, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43815,
    8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43815, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43815, 8, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43815, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43815, 8, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 43815, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43815, 11, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43815, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43815, 13, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩]
theorem group7_43815_valid : ∀ k ∈ group7Mask43815, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (43815 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 25641. -/
noncomputable def v25641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43815 group7_43815_valid 0 ⟨7, 43815, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25642. -/
noncomputable def v25642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43815 group7_43815_valid 1 ⟨7, 43815, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25643. -/
noncomputable def v25643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43815 group7_43815_valid 2 ⟨7, 43815, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25644. -/
noncomputable def v25644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43815 group7_43815_valid 3 ⟨7, 43815, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25645. -/
noncomputable def v25645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43815 group7_43815_valid 4 ⟨7, 43815, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25646. -/
noncomputable def v25646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43815 group7_43815_valid 5 ⟨7, 43815, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25647. -/
noncomputable def v25647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43815 group7_43815_valid 6 ⟨7, 43815, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25648. -/
noncomputable def v25648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43815 group7_43815_valid 7 ⟨7, 43815, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25649. -/
noncomputable def v25649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43815 group7_43815_valid 8 ⟨7, 43815, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25650. -/
noncomputable def v25650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43815 group7_43815_valid 9 ⟨7, 43815, 1, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25651. -/
noncomputable def v25651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43815 group7_43815_valid 10 ⟨7, 43815, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25652. -/
noncomputable def v25652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43815 group7_43815_valid 11 ⟨7, 43815, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25653. -/
noncomputable def v25653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43815 group7_43815_valid 12 ⟨7, 43815, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25654. -/
noncomputable def v25654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43815 group7_43815_valid 13 ⟨7, 43815, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25655. -/
noncomputable def v25655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43815 group7_43815_valid 14 ⟨7, 43815, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25656. -/
noncomputable def v25656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43815 group7_43815_valid 15 ⟨7, 43815, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25657. -/
noncomputable def v25657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43815 group7_43815_valid 16 ⟨7, 43815, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25658. -/
noncomputable def v25658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43815 group7_43815_valid 17 ⟨7, 43815, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25659. -/
noncomputable def v25659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43815 group7_43815_valid 18 ⟨7, 43815, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25660. -/
noncomputable def v25660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43815 group7_43815_valid 19 ⟨7, 43815, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25661. -/
noncomputable def v25661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43815 group7_43815_valid 20 ⟨7, 43815, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25662. -/
noncomputable def v25662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43815 group7_43815_valid 21 ⟨7, 43815, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25663. -/
noncomputable def v25663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43815 group7_43815_valid 22 ⟨7, 43815, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25664. -/
noncomputable def v25664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43815 group7_43815_valid 23 ⟨7, 43815, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25665. -/
noncomputable def v25665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43815 group7_43815_valid 24 ⟨7, 43815, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25666. -/
noncomputable def v25666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43815 group7_43815_valid 25 ⟨7, 43815, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25667. -/
noncomputable def v25667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43815 group7_43815_valid 26 ⟨7, 43815, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 43821. -/
noncomputable def group7Mask43821 : List PatternKey := [⟨7, 43821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 43821, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43821, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43821, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43821, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43821,
    0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43821, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43821, 0, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43821, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43821, 3, 3, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43821, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43821, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 43821, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43821, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 43821, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43821, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43821, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43821, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43821,
    8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43821, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43821, 8, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43821, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43821, 8, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 43821, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43821, 9, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 43821, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43821, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩]
theorem group7_43821_valid : ∀ k ∈ group7Mask43821, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (43821 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 25668. -/
noncomputable def v25668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43821 group7_43821_valid 0 ⟨7, 43821, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25669. -/
noncomputable def v25669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43821 group7_43821_valid 1 ⟨7, 43821, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25670. -/
noncomputable def v25670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43821 group7_43821_valid 2 ⟨7, 43821, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25671. -/
noncomputable def v25671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43821 group7_43821_valid 3 ⟨7, 43821, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25672. -/
noncomputable def v25672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43821 group7_43821_valid 4 ⟨7, 43821, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25673. -/
noncomputable def v25673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43821 group7_43821_valid 5 ⟨7, 43821, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25674. -/
noncomputable def v25674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43821 group7_43821_valid 6 ⟨7, 43821, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25675. -/
noncomputable def v25675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43821 group7_43821_valid 7 ⟨7, 43821, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25676. -/
noncomputable def v25676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43821 group7_43821_valid 8 ⟨7, 43821, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25677. -/
noncomputable def v25677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43821 group7_43821_valid 9 ⟨7, 43821, 3, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25678. -/
noncomputable def v25678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43821 group7_43821_valid 10 ⟨7, 43821, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25679. -/
noncomputable def v25679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43821 group7_43821_valid 11 ⟨7, 43821, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25680. -/
noncomputable def v25680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43821 group7_43821_valid 12 ⟨7, 43821, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25681. -/
noncomputable def v25681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43821 group7_43821_valid 13 ⟨7, 43821, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25682. -/
noncomputable def v25682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43821 group7_43821_valid 14 ⟨7, 43821, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25683. -/
noncomputable def v25683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43821 group7_43821_valid 15 ⟨7, 43821, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25684. -/
noncomputable def v25684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43821 group7_43821_valid 16 ⟨7, 43821, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25685. -/
noncomputable def v25685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43821 group7_43821_valid 17 ⟨7, 43821, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25686. -/
noncomputable def v25686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43821 group7_43821_valid 18 ⟨7, 43821, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25687. -/
noncomputable def v25687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43821 group7_43821_valid 19 ⟨7, 43821, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25688. -/
noncomputable def v25688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43821 group7_43821_valid 20 ⟨7, 43821, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25689. -/
noncomputable def v25689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43821 group7_43821_valid 21 ⟨7, 43821, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25690. -/
noncomputable def v25690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43821 group7_43821_valid 22 ⟨7, 43821, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25691. -/
noncomputable def v25691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43821 group7_43821_valid 23 ⟨7, 43821, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25692. -/
noncomputable def v25692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43821 group7_43821_valid 24 ⟨7, 43821, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25693. -/
noncomputable def v25693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43821 group7_43821_valid 25 ⟨7, 43821, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25694. -/
noncomputable def v25694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43821 group7_43821_valid 26 ⟨7, 43821, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 43823. -/
noncomputable def group7Mask43823 : List PatternKey := [⟨7, 43823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 43823, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43823, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43823, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43823, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43823,
    0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43823, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43823, 0, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43823, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43823, 0, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 43823, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43823, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43823, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43823, 2, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 43823, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43823, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43823, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43823, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43823,
    5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43823, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43823, 5, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43823, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43823, 8, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43823, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43823, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43823, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43823, 8, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 43823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43823, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 43823, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_43823_valid : ∀ k ∈ group7Mask43823, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (43823 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 25695. -/
noncomputable def v25695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43823 group7_43823_valid 0 ⟨7, 43823, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25696. -/
noncomputable def v25696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43823 group7_43823_valid 1 ⟨7, 43823, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25697. -/
noncomputable def v25697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43823 group7_43823_valid 2 ⟨7, 43823, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25698. -/
noncomputable def v25698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43823 group7_43823_valid 3 ⟨7, 43823, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25699. -/
noncomputable def v25699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43823 group7_43823_valid 4 ⟨7, 43823, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25700. -/
noncomputable def v25700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43823 group7_43823_valid 5 ⟨7, 43823, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25701. -/
noncomputable def v25701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43823 group7_43823_valid 6 ⟨7, 43823, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25702. -/
noncomputable def v25702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43823 group7_43823_valid 7 ⟨7, 43823, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25703. -/
noncomputable def v25703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43823 group7_43823_valid 8 ⟨7, 43823, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25704. -/
noncomputable def v25704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43823 group7_43823_valid 9 ⟨7, 43823, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25705. -/
noncomputable def v25705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43823 group7_43823_valid 10 ⟨7, 43823, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25706. -/
noncomputable def v25706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43823 group7_43823_valid 11 ⟨7, 43823, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25707. -/
noncomputable def v25707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43823 group7_43823_valid 12 ⟨7, 43823, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25708. -/
noncomputable def v25708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43823 group7_43823_valid 13 ⟨7, 43823, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25709. -/
noncomputable def v25709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43823 group7_43823_valid 14 ⟨7, 43823, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25710. -/
noncomputable def v25710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43823 group7_43823_valid 15 ⟨7, 43823, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25711. -/
noncomputable def v25711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43823 group7_43823_valid 16 ⟨7, 43823, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25712. -/
noncomputable def v25712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43823 group7_43823_valid 17 ⟨7, 43823, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25713. -/
noncomputable def v25713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43823 group7_43823_valid 18 ⟨7, 43823, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25714. -/
noncomputable def v25714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43823 group7_43823_valid 19 ⟨7, 43823, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25715. -/
noncomputable def v25715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43823 group7_43823_valid 20 ⟨7, 43823, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25716. -/
noncomputable def v25716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43823 group7_43823_valid 21 ⟨7, 43823, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25717. -/
noncomputable def v25717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43823 group7_43823_valid 22 ⟨7, 43823, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25718. -/
noncomputable def v25718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43823 group7_43823_valid 23 ⟨7, 43823, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25719. -/
noncomputable def v25719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43823 group7_43823_valid 24 ⟨7, 43823, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25720. -/
noncomputable def v25720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43823 group7_43823_valid 25 ⟨7, 43823, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25721. -/
noncomputable def v25721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43823 group7_43823_valid 26 ⟨7, 43823, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25722. -/
noncomputable def v25722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43823 group7_43823_valid 27 ⟨7, 43823, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25723. -/
noncomputable def v25723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43823 group7_43823_valid 28 ⟨7, 43823, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25724. -/
noncomputable def v25724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43823 group7_43823_valid 29 ⟨7, 43823, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25725. -/
noncomputable def v25725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43823 group7_43823_valid 30 ⟨7, 43823, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 43839. -/
noncomputable def group7Mask43839 : List PatternKey := [⟨7, 43839, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 43839, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43839, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43839, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43839, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43839,
    0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43839, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43839, 5, 5,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43839, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43839, 8, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43839, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43839, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩]
theorem group7_43839_valid : ∀ k ∈ group7Mask43839, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (43839 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 25726. -/
noncomputable def v25726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43839 group7_43839_valid 0 ⟨7, 43839, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25727. -/
noncomputable def v25727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43839 group7_43839_valid 1 ⟨7, 43839, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25728. -/
noncomputable def v25728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43839 group7_43839_valid 2 ⟨7, 43839, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25729. -/
noncomputable def v25729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43839 group7_43839_valid 3 ⟨7, 43839, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25730. -/
noncomputable def v25730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43839 group7_43839_valid 4 ⟨7, 43839, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25731. -/
noncomputable def v25731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43839 group7_43839_valid 5 ⟨7, 43839, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25732. -/
noncomputable def v25732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43839 group7_43839_valid 6 ⟨7, 43839, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25733. -/
noncomputable def v25733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43839 group7_43839_valid 7 ⟨7, 43839, 5, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25734. -/
noncomputable def v25734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43839 group7_43839_valid 8 ⟨7, 43839, 5, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25735. -/
noncomputable def v25735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43839 group7_43839_valid 9 ⟨7, 43839, 8, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25736. -/
noncomputable def v25736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43839 group7_43839_valid 10 ⟨7, 43839, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25737. -/
noncomputable def v25737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43839 group7_43839_valid 11 ⟨7, 43839, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 43878. -/
noncomputable def group7Mask43878 : List PatternKey := [⟨7, 43878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 43878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878,
    1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 1, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 2, 2, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43878, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 43878, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 43878, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43878, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878,
    5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 5, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 5, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43878, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43878, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 6, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 43878, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43878, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878,
    8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 8, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 9, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43878, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 9, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43878, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 43878, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 43878, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43878, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_43878_valid : ∀ k ∈ group7Mask43878, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (43878 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 25738. -/
noncomputable def v25738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 0 ⟨7, 43878, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25739. -/
noncomputable def v25739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 1 ⟨7, 43878, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25740. -/
noncomputable def v25740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 2 ⟨7, 43878, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25741. -/
noncomputable def v25741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 3 ⟨7, 43878, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25742. -/
noncomputable def v25742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 4 ⟨7, 43878, 1, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25743. -/
noncomputable def v25743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 5 ⟨7, 43878, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25744. -/
noncomputable def v25744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 6 ⟨7, 43878, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25745. -/
noncomputable def v25745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 7 ⟨7, 43878, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25746. -/
noncomputable def v25746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 8 ⟨7, 43878, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25747. -/
noncomputable def v25747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 9 ⟨7, 43878, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25748. -/
noncomputable def v25748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 10 ⟨7, 43878, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25749. -/
noncomputable def v25749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 11 ⟨7, 43878, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25750. -/
noncomputable def v25750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 12 ⟨7, 43878, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25751. -/
noncomputable def v25751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 13 ⟨7, 43878, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25752. -/
noncomputable def v25752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 14 ⟨7, 43878, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25753. -/
noncomputable def v25753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 15 ⟨7, 43878, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25754. -/
noncomputable def v25754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 16 ⟨7, 43878, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25755. -/
noncomputable def v25755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 17 ⟨7, 43878, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25756. -/
noncomputable def v25756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 18 ⟨7, 43878, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25757. -/
noncomputable def v25757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 19 ⟨7, 43878, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25758. -/
noncomputable def v25758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 20 ⟨7, 43878, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25759. -/
noncomputable def v25759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 21 ⟨7, 43878, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25760. -/
noncomputable def v25760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 22 ⟨7, 43878, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25761. -/
noncomputable def v25761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 23 ⟨7, 43878, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25762. -/
noncomputable def v25762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 24 ⟨7, 43878, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25763. -/
noncomputable def v25763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 25 ⟨7, 43878, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25764. -/
noncomputable def v25764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 26 ⟨7, 43878, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25765. -/
noncomputable def v25765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 27 ⟨7, 43878, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25766. -/
noncomputable def v25766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 28 ⟨7, 43878, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25767. -/
noncomputable def v25767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 29 ⟨7, 43878, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25768. -/
noncomputable def v25768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 30 ⟨7, 43878, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25769. -/
noncomputable def v25769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 31 ⟨7, 43878, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25770. -/
noncomputable def v25770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 32 ⟨7, 43878, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25771. -/
noncomputable def v25771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 33 ⟨7, 43878, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25772. -/
noncomputable def v25772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 34 ⟨7, 43878, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25773. -/
noncomputable def v25773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 35 ⟨7, 43878, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25774. -/
noncomputable def v25774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 36 ⟨7, 43878, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25775. -/
noncomputable def v25775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 37 ⟨7, 43878, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25776. -/
noncomputable def v25776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 38 ⟨7, 43878, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25777. -/
noncomputable def v25777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 39 ⟨7, 43878, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25778. -/
noncomputable def v25778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 40 ⟨7, 43878, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25779. -/
noncomputable def v25779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 41 ⟨7, 43878, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25780. -/
noncomputable def v25780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 42 ⟨7, 43878, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25781. -/
noncomputable def v25781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 43 ⟨7, 43878, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25782. -/
noncomputable def v25782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43878 group7_43878_valid 44 ⟨7, 43878, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 43879. -/
noncomputable def group7Mask43879 : List PatternKey := [⟨7, 43879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 43879, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43879, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879,
    0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 0, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 0, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 1, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 43879, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43879, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879,
    1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 2, 5,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 2, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43879, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43879, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 2, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 43879, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43879, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879,
    5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 5, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 6, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43879, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 43879, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 6, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 43879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43879, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879,
    8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 9, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 9, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 11, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43879, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 13, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 43879, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩]
theorem group7_43879_valid : ∀ k ∈ group7Mask43879, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (43879 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 25783. -/
noncomputable def v25783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 0 ⟨7, 43879, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25784. -/
noncomputable def v25784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 1 ⟨7, 43879, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25785. -/
noncomputable def v25785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 2 ⟨7, 43879, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25786. -/
noncomputable def v25786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 3 ⟨7, 43879, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25787. -/
noncomputable def v25787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 4 ⟨7, 43879, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25788. -/
noncomputable def v25788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 5 ⟨7, 43879, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25789. -/
noncomputable def v25789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 6 ⟨7, 43879, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25790. -/
noncomputable def v25790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 7 ⟨7, 43879, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25791. -/
noncomputable def v25791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 8 ⟨7, 43879, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25792. -/
noncomputable def v25792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 9 ⟨7, 43879, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25793. -/
noncomputable def v25793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 10 ⟨7, 43879, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25794. -/
noncomputable def v25794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 11 ⟨7, 43879, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25795. -/
noncomputable def v25795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 12 ⟨7, 43879, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25796. -/
noncomputable def v25796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 13 ⟨7, 43879, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25797. -/
noncomputable def v25797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 14 ⟨7, 43879, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25798. -/
noncomputable def v25798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 15 ⟨7, 43879, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25799. -/
noncomputable def v25799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 16 ⟨7, 43879, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25800. -/
noncomputable def v25800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 17 ⟨7, 43879, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25801. -/
noncomputable def v25801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 18 ⟨7, 43879, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25802. -/
noncomputable def v25802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 19 ⟨7, 43879, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25803. -/
noncomputable def v25803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 20 ⟨7, 43879, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25804. -/
noncomputable def v25804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 21 ⟨7, 43879, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25805. -/
noncomputable def v25805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 22 ⟨7, 43879, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25806. -/
noncomputable def v25806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 23 ⟨7, 43879, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25807. -/
noncomputable def v25807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 24 ⟨7, 43879, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25808. -/
noncomputable def v25808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 25 ⟨7, 43879, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25809. -/
noncomputable def v25809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 26 ⟨7, 43879, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25810. -/
noncomputable def v25810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 27 ⟨7, 43879, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25811. -/
noncomputable def v25811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 28 ⟨7, 43879, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25812. -/
noncomputable def v25812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 29 ⟨7, 43879, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25813. -/
noncomputable def v25813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 30 ⟨7, 43879, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25814. -/
noncomputable def v25814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 31 ⟨7, 43879, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25815. -/
noncomputable def v25815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 32 ⟨7, 43879, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25816. -/
noncomputable def v25816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 33 ⟨7, 43879, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25817. -/
noncomputable def v25817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 34 ⟨7, 43879, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25818. -/
noncomputable def v25818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 35 ⟨7, 43879, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25819. -/
noncomputable def v25819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 36 ⟨7, 43879, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25820. -/
noncomputable def v25820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 37 ⟨7, 43879, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25821. -/
noncomputable def v25821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 38 ⟨7, 43879, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25822. -/
noncomputable def v25822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 39 ⟨7, 43879, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25823. -/
noncomputable def v25823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 40 ⟨7, 43879, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25824. -/
noncomputable def v25824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 41 ⟨7, 43879, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25825. -/
noncomputable def v25825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 42 ⟨7, 43879, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25826. -/
noncomputable def v25826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 43 ⟨7, 43879, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25827. -/
noncomputable def v25827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 44 ⟨7, 43879, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25828. -/
noncomputable def v25828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 45 ⟨7, 43879, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25829. -/
noncomputable def v25829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 46 ⟨7, 43879, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25830. -/
noncomputable def v25830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 47 ⟨7, 43879, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25831. -/
noncomputable def v25831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 48 ⟨7, 43879, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25832. -/
noncomputable def v25832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 49 ⟨7, 43879, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25833. -/
noncomputable def v25833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 50 ⟨7, 43879, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25834. -/
noncomputable def v25834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 51 ⟨7, 43879, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25835. -/
noncomputable def v25835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 52 ⟨7, 43879, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25836. -/
noncomputable def v25836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 53 ⟨7, 43879, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25837. -/
noncomputable def v25837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43879 group7_43879_valid 54 ⟨7, 43879, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 43884. -/
noncomputable def group7Mask43884 : List PatternKey := [⟨7, 43884, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 43884, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43884, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43884, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43884, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43884,
    2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43884, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43884, 2, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43884, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43884, 5, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 43884, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43884, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 43884, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43884, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 43884, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43884, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    43884, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43884, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43884,
    8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43884, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43884, 8, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43884, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43884, 8, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 43884, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43884, 9, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 43884, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43884, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩]
theorem group7_43884_valid : ∀ k ∈ group7Mask43884, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (43884 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 25838. -/
noncomputable def v25838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43884 group7_43884_valid 0 ⟨7, 43884, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25839. -/
noncomputable def v25839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43884 group7_43884_valid 1 ⟨7, 43884, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25840. -/
noncomputable def v25840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43884 group7_43884_valid 2 ⟨7, 43884, 2, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25841. -/
noncomputable def v25841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43884 group7_43884_valid 3 ⟨7, 43884, 2, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25842. -/
noncomputable def v25842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43884 group7_43884_valid 4 ⟨7, 43884, 2, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25843. -/
noncomputable def v25843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43884 group7_43884_valid 5 ⟨7, 43884, 2, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25844. -/
noncomputable def v25844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43884 group7_43884_valid 6 ⟨7, 43884, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25845. -/
noncomputable def v25845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43884 group7_43884_valid 7 ⟨7, 43884, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25846. -/
noncomputable def v25846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43884 group7_43884_valid 8 ⟨7, 43884, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25847. -/
noncomputable def v25847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43884 group7_43884_valid 9 ⟨7, 43884, 5, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25848. -/
noncomputable def v25848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43884 group7_43884_valid 10 ⟨7, 43884, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25849. -/
noncomputable def v25849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43884 group7_43884_valid 11 ⟨7, 43884, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25850. -/
noncomputable def v25850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43884 group7_43884_valid 12 ⟨7, 43884, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25851. -/
noncomputable def v25851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43884 group7_43884_valid 13 ⟨7, 43884, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25852. -/
noncomputable def v25852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43884 group7_43884_valid 14 ⟨7, 43884, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25853. -/
noncomputable def v25853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43884 group7_43884_valid 15 ⟨7, 43884, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25854. -/
noncomputable def v25854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43884 group7_43884_valid 16 ⟨7, 43884, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25855. -/
noncomputable def v25855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43884 group7_43884_valid 17 ⟨7, 43884, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25856. -/
noncomputable def v25856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43884 group7_43884_valid 18 ⟨7, 43884, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25857. -/
noncomputable def v25857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43884 group7_43884_valid 19 ⟨7, 43884, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25858. -/
noncomputable def v25858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43884 group7_43884_valid 20 ⟨7, 43884, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25859. -/
noncomputable def v25859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43884 group7_43884_valid 21 ⟨7, 43884, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25860. -/
noncomputable def v25860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43884 group7_43884_valid 22 ⟨7, 43884, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25861. -/
noncomputable def v25861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43884 group7_43884_valid 23 ⟨7, 43884, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25862. -/
noncomputable def v25862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43884 group7_43884_valid 24 ⟨7, 43884, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25863. -/
noncomputable def v25863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43884 group7_43884_valid 25 ⟨7, 43884, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25864. -/
noncomputable def v25864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask43884 group7_43884_valid 26 ⟨7, 43884, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
end EN.Certificate.SharedKeys
