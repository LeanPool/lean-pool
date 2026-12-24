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
/-- The canonical keys on 7 active vertices and adjacency mask 376047. -/
noncomputable def group7Mask376047 : List PatternKey := [⟨7, 376047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 376047, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376047, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376047, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376047, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376047, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376047, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376047, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376047, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376047, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376047, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376047, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376047, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376047, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376047, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376047, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376047, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376047, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376047, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376047, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376047, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376047, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376047, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376047, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376047, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376047, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376047, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376047, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376047, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376047, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376047, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376047, 13, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_376047_valid : ∀ k ∈ group7Mask376047, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (376047 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 44229. -/
noncomputable def v44229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 0 ⟨7, 376047, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44230. -/
noncomputable def v44230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 1 ⟨7, 376047, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44231. -/
noncomputable def v44231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 2 ⟨7, 376047, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44232. -/
noncomputable def v44232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 3 ⟨7, 376047, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44233. -/
noncomputable def v44233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 4 ⟨7, 376047, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44234. -/
noncomputable def v44234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 5 ⟨7, 376047, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44235. -/
noncomputable def v44235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 6 ⟨7, 376047, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44236. -/
noncomputable def v44236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 7 ⟨7, 376047, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44237. -/
noncomputable def v44237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 8 ⟨7, 376047, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44238. -/
noncomputable def v44238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 9 ⟨7, 376047, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44239. -/
noncomputable def v44239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 10 ⟨7, 376047, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44240. -/
noncomputable def v44240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 11 ⟨7, 376047, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44241. -/
noncomputable def v44241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 12 ⟨7, 376047, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44242. -/
noncomputable def v44242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 13 ⟨7, 376047, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44243. -/
noncomputable def v44243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 14 ⟨7, 376047, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44244. -/
noncomputable def v44244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 15 ⟨7, 376047, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44245. -/
noncomputable def v44245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 16 ⟨7, 376047, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44246. -/
noncomputable def v44246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 17 ⟨7, 376047, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44247. -/
noncomputable def v44247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 18 ⟨7, 376047, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44248. -/
noncomputable def v44248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 19 ⟨7, 376047, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44249. -/
noncomputable def v44249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 20 ⟨7, 376047, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44250. -/
noncomputable def v44250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 21 ⟨7, 376047, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44251. -/
noncomputable def v44251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 22 ⟨7, 376047, 1, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44252. -/
noncomputable def v44252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 23 ⟨7, 376047, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44253. -/
noncomputable def v44253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 24 ⟨7, 376047, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44254. -/
noncomputable def v44254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 25 ⟨7, 376047, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44255. -/
noncomputable def v44255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 26 ⟨7, 376047, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44256. -/
noncomputable def v44256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 27 ⟨7, 376047, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44257. -/
noncomputable def v44257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 28 ⟨7, 376047, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44258. -/
noncomputable def v44258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 29 ⟨7, 376047, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44259. -/
noncomputable def v44259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 30 ⟨7, 376047, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44260. -/
noncomputable def v44260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 31 ⟨7, 376047, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44261. -/
noncomputable def v44261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 32 ⟨7, 376047, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44262. -/
noncomputable def v44262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 33 ⟨7, 376047, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44263. -/
noncomputable def v44263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 34 ⟨7, 376047, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44264. -/
noncomputable def v44264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 35 ⟨7, 376047, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44265. -/
noncomputable def v44265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 36 ⟨7, 376047, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44266. -/
noncomputable def v44266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 37 ⟨7, 376047, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44267. -/
noncomputable def v44267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 38 ⟨7, 376047, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44268. -/
noncomputable def v44268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 39 ⟨7, 376047, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44269. -/
noncomputable def v44269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 40 ⟨7, 376047, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44270. -/
noncomputable def v44270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 41 ⟨7, 376047, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44271. -/
noncomputable def v44271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 42 ⟨7, 376047, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44272. -/
noncomputable def v44272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 43 ⟨7, 376047, 6, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44273. -/
noncomputable def v44273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 44 ⟨7, 376047, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44274. -/
noncomputable def v44274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 45 ⟨7, 376047, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44275. -/
noncomputable def v44275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 46 ⟨7, 376047, 6, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44276. -/
noncomputable def v44276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 47 ⟨7, 376047, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44277. -/
noncomputable def v44277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 48 ⟨7, 376047, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44278. -/
noncomputable def v44278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 49 ⟨7, 376047, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44279. -/
noncomputable def v44279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 50 ⟨7, 376047, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44280. -/
noncomputable def v44280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 51 ⟨7, 376047, 10, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44281. -/
noncomputable def v44281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 52 ⟨7, 376047, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44282. -/
noncomputable def v44282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 53 ⟨7, 376047, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44283. -/
noncomputable def v44283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 54 ⟨7, 376047, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44284. -/
noncomputable def v44284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 55 ⟨7, 376047, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44285. -/
noncomputable def v44285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 56 ⟨7, 376047, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44286. -/
noncomputable def v44286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 57 ⟨7, 376047, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44287. -/
noncomputable def v44287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 58 ⟨7, 376047, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44288. -/
noncomputable def v44288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 59 ⟨7, 376047, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44289. -/
noncomputable def v44289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 60 ⟨7, 376047, 12, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44290. -/
noncomputable def v44290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 61 ⟨7, 376047, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44291. -/
noncomputable def v44291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 62 ⟨7, 376047, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44292. -/
noncomputable def v44292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 63 ⟨7, 376047, 13, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44293. -/
noncomputable def v44293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376047 group7_376047_valid 64 ⟨7, 376047, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 376056. -/
noncomputable def group7Mask376056 : List PatternKey := [⟨7, 376056, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 376056, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376056, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376056, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376056, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376056, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376056, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376056, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376056, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376056, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376056, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376056, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376056, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376056, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376056, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376056, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376056, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376056, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376056, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376056, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_376056_valid : ∀ k ∈ group7Mask376056, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (376056 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 44294. -/
noncomputable def v44294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376056 group7_376056_valid 0 ⟨7, 376056, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44295. -/
noncomputable def v44295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376056 group7_376056_valid 1 ⟨7, 376056, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44296. -/
noncomputable def v44296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376056 group7_376056_valid 2 ⟨7, 376056, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44297. -/
noncomputable def v44297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376056 group7_376056_valid 3 ⟨7, 376056, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44298. -/
noncomputable def v44298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376056 group7_376056_valid 4 ⟨7, 376056, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44299. -/
noncomputable def v44299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376056 group7_376056_valid 5 ⟨7, 376056, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44300. -/
noncomputable def v44300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376056 group7_376056_valid 6 ⟨7, 376056, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44301. -/
noncomputable def v44301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376056 group7_376056_valid 7 ⟨7, 376056, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44302. -/
noncomputable def v44302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376056 group7_376056_valid 8 ⟨7, 376056, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44303. -/
noncomputable def v44303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376056 group7_376056_valid 9 ⟨7, 376056, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44304. -/
noncomputable def v44304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376056 group7_376056_valid 10 ⟨7, 376056, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44305. -/
noncomputable def v44305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376056 group7_376056_valid 11 ⟨7, 376056, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44306. -/
noncomputable def v44306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376056 group7_376056_valid 12 ⟨7, 376056, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44307. -/
noncomputable def v44307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376056 group7_376056_valid 13 ⟨7, 376056, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44308. -/
noncomputable def v44308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376056 group7_376056_valid 14 ⟨7, 376056, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44309. -/
noncomputable def v44309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376056 group7_376056_valid 15 ⟨7, 376056, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44310. -/
noncomputable def v44310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376056 group7_376056_valid 16 ⟨7, 376056, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44311. -/
noncomputable def v44311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376056 group7_376056_valid 17 ⟨7, 376056, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44312. -/
noncomputable def v44312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376056 group7_376056_valid 18 ⟨7, 376056, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44313. -/
noncomputable def v44313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376056 group7_376056_valid 19 ⟨7, 376056, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 376057. -/
noncomputable def group7Mask376057 : List PatternKey := [⟨7, 376057, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 376057, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376057, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376057, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376057, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376057, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376057, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376057, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376057, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376057, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376057, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376057, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376057, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376057, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376057, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376057, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376057, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376057, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376057, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376057, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376057, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376057, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376057, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376057, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376057, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_376057_valid : ∀ k ∈ group7Mask376057, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (376057 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 44314. -/
noncomputable def v44314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376057 group7_376057_valid 0 ⟨7, 376057, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44315. -/
noncomputable def v44315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376057 group7_376057_valid 1 ⟨7, 376057, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44316. -/
noncomputable def v44316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376057 group7_376057_valid 2 ⟨7, 376057, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44317. -/
noncomputable def v44317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376057 group7_376057_valid 3 ⟨7, 376057, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44318. -/
noncomputable def v44318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376057 group7_376057_valid 4 ⟨7, 376057, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44319. -/
noncomputable def v44319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376057 group7_376057_valid 5 ⟨7, 376057, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44320. -/
noncomputable def v44320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376057 group7_376057_valid 6 ⟨7, 376057, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44321. -/
noncomputable def v44321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376057 group7_376057_valid 7 ⟨7, 376057, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44322. -/
noncomputable def v44322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376057 group7_376057_valid 8 ⟨7, 376057, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44323. -/
noncomputable def v44323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376057 group7_376057_valid 9 ⟨7, 376057, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44324. -/
noncomputable def v44324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376057 group7_376057_valid 10 ⟨7, 376057, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44325. -/
noncomputable def v44325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376057 group7_376057_valid 11 ⟨7, 376057, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44326. -/
noncomputable def v44326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376057 group7_376057_valid 12 ⟨7, 376057, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44327. -/
noncomputable def v44327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376057 group7_376057_valid 13 ⟨7, 376057, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44328. -/
noncomputable def v44328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376057 group7_376057_valid 14 ⟨7, 376057, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44329. -/
noncomputable def v44329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376057 group7_376057_valid 15 ⟨7, 376057, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44330. -/
noncomputable def v44330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376057 group7_376057_valid 16 ⟨7, 376057, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44331. -/
noncomputable def v44331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376057 group7_376057_valid 17 ⟨7, 376057, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44332. -/
noncomputable def v44332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376057 group7_376057_valid 18 ⟨7, 376057, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44333. -/
noncomputable def v44333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376057 group7_376057_valid 19 ⟨7, 376057, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44334. -/
noncomputable def v44334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376057 group7_376057_valid 20 ⟨7, 376057, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44335. -/
noncomputable def v44335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376057 group7_376057_valid 21 ⟨7, 376057, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44336. -/
noncomputable def v44336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376057 group7_376057_valid 22 ⟨7, 376057, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44337. -/
noncomputable def v44337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376057 group7_376057_valid 23 ⟨7, 376057, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44338. -/
noncomputable def v44338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376057 group7_376057_valid 24 ⟨7, 376057, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 376058. -/
noncomputable def group7Mask376058 : List PatternKey := [⟨7, 376058, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 376058, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376058, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376058, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376058, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376058, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376058, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376058, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376058, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376058, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376058, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376058, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376058, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376058, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376058, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376058, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376058, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376058, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376058, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376058, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376058, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376058, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376058, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376058, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376058, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376058, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376058, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376058, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376058, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376058, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376058, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_376058_valid : ∀ k ∈ group7Mask376058, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (376058 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 44339. -/
noncomputable def v44339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 0 ⟨7, 376058, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44340. -/
noncomputable def v44340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 1 ⟨7, 376058, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44341. -/
noncomputable def v44341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 2 ⟨7, 376058, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44342. -/
noncomputable def v44342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 3 ⟨7, 376058, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44343. -/
noncomputable def v44343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 4 ⟨7, 376058, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44344. -/
noncomputable def v44344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 5 ⟨7, 376058, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44345. -/
noncomputable def v44345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 6 ⟨7, 376058, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44346. -/
noncomputable def v44346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 7 ⟨7, 376058, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44347. -/
noncomputable def v44347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 8 ⟨7, 376058, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44348. -/
noncomputable def v44348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 9 ⟨7, 376058, 1, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44349. -/
noncomputable def v44349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 10 ⟨7, 376058, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44350. -/
noncomputable def v44350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 11 ⟨7, 376058, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44351. -/
noncomputable def v44351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 12 ⟨7, 376058, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44352. -/
noncomputable def v44352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 13 ⟨7, 376058, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44353. -/
noncomputable def v44353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 14 ⟨7, 376058, 3, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44354. -/
noncomputable def v44354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 15 ⟨7, 376058, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44355. -/
noncomputable def v44355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 16 ⟨7, 376058, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44356. -/
noncomputable def v44356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 17 ⟨7, 376058, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44357. -/
noncomputable def v44357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 18 ⟨7, 376058, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44358. -/
noncomputable def v44358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 19 ⟨7, 376058, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44359. -/
noncomputable def v44359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 20 ⟨7, 376058, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44360. -/
noncomputable def v44360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 21 ⟨7, 376058, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44361. -/
noncomputable def v44361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 22 ⟨7, 376058, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44362. -/
noncomputable def v44362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 23 ⟨7, 376058, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44363. -/
noncomputable def v44363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 24 ⟨7, 376058, 5, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44364. -/
noncomputable def v44364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 25 ⟨7, 376058, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44365. -/
noncomputable def v44365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 26 ⟨7, 376058, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44366. -/
noncomputable def v44366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 27 ⟨7, 376058, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44367. -/
noncomputable def v44367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 28 ⟨7, 376058, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44368. -/
noncomputable def v44368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 29 ⟨7, 376058, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44369. -/
noncomputable def v44369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 30 ⟨7, 376058, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44370. -/
noncomputable def v44370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 31 ⟨7, 376058, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44371. -/
noncomputable def v44371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 32 ⟨7, 376058, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44372. -/
noncomputable def v44372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 33 ⟨7, 376058, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44373. -/
noncomputable def v44373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 34 ⟨7, 376058, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44374. -/
noncomputable def v44374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 35 ⟨7, 376058, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44375. -/
noncomputable def v44375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 36 ⟨7, 376058, 6, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44376. -/
noncomputable def v44376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 37 ⟨7, 376058, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44377. -/
noncomputable def v44377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 38 ⟨7, 376058, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44378. -/
noncomputable def v44378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 39 ⟨7, 376058, 7, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44379. -/
noncomputable def v44379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 40 ⟨7, 376058, 7, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44380. -/
noncomputable def v44380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 41 ⟨7, 376058, 7, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44381. -/
noncomputable def v44381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 42 ⟨7, 376058, 7, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44382. -/
noncomputable def v44382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 43 ⟨7, 376058, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44383. -/
noncomputable def v44383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 44 ⟨7, 376058, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44384. -/
noncomputable def v44384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 45 ⟨7, 376058, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44385. -/
noncomputable def v44385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 46 ⟨7, 376058, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44386. -/
noncomputable def v44386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 47 ⟨7, 376058, 10, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44387. -/
noncomputable def v44387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 48 ⟨7, 376058, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44388. -/
noncomputable def v44388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 49 ⟨7, 376058, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44389. -/
noncomputable def v44389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 50 ⟨7, 376058, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44390. -/
noncomputable def v44390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 51 ⟨7, 376058, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44391. -/
noncomputable def v44391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 52 ⟨7, 376058, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44392. -/
noncomputable def v44392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 53 ⟨7, 376058, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44393. -/
noncomputable def v44393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 54 ⟨7, 376058, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44394. -/
noncomputable def v44394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 55 ⟨7, 376058, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44395. -/
noncomputable def v44395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 56 ⟨7, 376058, 12, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44396. -/
noncomputable def v44396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 57 ⟨7, 376058, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44397. -/
noncomputable def v44397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 58 ⟨7, 376058, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44398. -/
noncomputable def v44398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 59 ⟨7, 376058, 15, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44399. -/
noncomputable def v44399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376058 group7_376058_valid 60 ⟨7, 376058, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 376059. -/
noncomputable def group7Mask376059 : List PatternKey := [⟨7, 376059, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 376059, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376059, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_376059_valid : ∀ k ∈ group7Mask376059, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (376059 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 44400. -/
noncomputable def v44400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 0 ⟨7, 376059, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44401. -/
noncomputable def v44401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 1 ⟨7, 376059, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44402. -/
noncomputable def v44402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 2 ⟨7, 376059, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44403. -/
noncomputable def v44403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 3 ⟨7, 376059, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44404. -/
noncomputable def v44404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 4 ⟨7, 376059, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44405. -/
noncomputable def v44405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 5 ⟨7, 376059, 0, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44406. -/
noncomputable def v44406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 6 ⟨7, 376059, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44407. -/
noncomputable def v44407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 7 ⟨7, 376059, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44408. -/
noncomputable def v44408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 8 ⟨7, 376059, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44409. -/
noncomputable def v44409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 9 ⟨7, 376059, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44410. -/
noncomputable def v44410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 10 ⟨7, 376059, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44411. -/
noncomputable def v44411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 11 ⟨7, 376059, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44412. -/
noncomputable def v44412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 12 ⟨7, 376059, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44413. -/
noncomputable def v44413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 13 ⟨7, 376059, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44414. -/
noncomputable def v44414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 14 ⟨7, 376059, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44415. -/
noncomputable def v44415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 15 ⟨7, 376059, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44416. -/
noncomputable def v44416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 16 ⟨7, 376059, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44417. -/
noncomputable def v44417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 17 ⟨7, 376059, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44418. -/
noncomputable def v44418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 18 ⟨7, 376059, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44419. -/
noncomputable def v44419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 19 ⟨7, 376059, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44420. -/
noncomputable def v44420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 20 ⟨7, 376059, 1, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44421. -/
noncomputable def v44421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 21 ⟨7, 376059, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44422. -/
noncomputable def v44422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 22 ⟨7, 376059, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44423. -/
noncomputable def v44423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 23 ⟨7, 376059, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44424. -/
noncomputable def v44424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 24 ⟨7, 376059, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44425. -/
noncomputable def v44425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 25 ⟨7, 376059, 3, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44426. -/
noncomputable def v44426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 26 ⟨7, 376059, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44427. -/
noncomputable def v44427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 27 ⟨7, 376059, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44428. -/
noncomputable def v44428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 28 ⟨7, 376059, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44429. -/
noncomputable def v44429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 29 ⟨7, 376059, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44430. -/
noncomputable def v44430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 30 ⟨7, 376059, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44431. -/
noncomputable def v44431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 31 ⟨7, 376059, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44432. -/
noncomputable def v44432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 32 ⟨7, 376059, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44433. -/
noncomputable def v44433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 33 ⟨7, 376059, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44434. -/
noncomputable def v44434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 34 ⟨7, 376059, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44435. -/
noncomputable def v44435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 35 ⟨7, 376059, 5, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44436. -/
noncomputable def v44436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 36 ⟨7, 376059, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44437. -/
noncomputable def v44437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 37 ⟨7, 376059, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44438. -/
noncomputable def v44438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 38 ⟨7, 376059, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44439. -/
noncomputable def v44439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 39 ⟨7, 376059, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44440. -/
noncomputable def v44440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 40 ⟨7, 376059, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44441. -/
noncomputable def v44441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 41 ⟨7, 376059, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44442. -/
noncomputable def v44442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 42 ⟨7, 376059, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44443. -/
noncomputable def v44443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 43 ⟨7, 376059, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44444. -/
noncomputable def v44444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 44 ⟨7, 376059, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44445. -/
noncomputable def v44445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 45 ⟨7, 376059, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44446. -/
noncomputable def v44446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 46 ⟨7, 376059, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44447. -/
noncomputable def v44447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 47 ⟨7, 376059, 6, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44448. -/
noncomputable def v44448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 48 ⟨7, 376059, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44449. -/
noncomputable def v44449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 49 ⟨7, 376059, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44450. -/
noncomputable def v44450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 50 ⟨7, 376059, 7, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44451. -/
noncomputable def v44451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 51 ⟨7, 376059, 7, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44452. -/
noncomputable def v44452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 52 ⟨7, 376059, 7, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44453. -/
noncomputable def v44453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 53 ⟨7, 376059, 7, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44454. -/
noncomputable def v44454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 54 ⟨7, 376059, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44455. -/
noncomputable def v44455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 55 ⟨7, 376059, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44456. -/
noncomputable def v44456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 56 ⟨7, 376059, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44457. -/
noncomputable def v44457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 57 ⟨7, 376059, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44458. -/
noncomputable def v44458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 58 ⟨7, 376059, 10, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44459. -/
noncomputable def v44459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 59 ⟨7, 376059, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44460. -/
noncomputable def v44460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 60 ⟨7, 376059, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44461. -/
noncomputable def v44461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 61 ⟨7, 376059, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44462. -/
noncomputable def v44462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 62 ⟨7, 376059, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44463. -/
noncomputable def v44463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 63 ⟨7, 376059, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44464. -/
noncomputable def v44464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 64 ⟨7, 376059, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44465. -/
noncomputable def v44465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 65 ⟨7, 376059, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44466. -/
noncomputable def v44466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 66 ⟨7, 376059, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44467. -/
noncomputable def v44467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 67 ⟨7, 376059, 12, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44468. -/
noncomputable def v44468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 68 ⟨7, 376059, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44469. -/
noncomputable def v44469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 69 ⟨7, 376059, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44470. -/
noncomputable def v44470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 70 ⟨7, 376059, 15, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44471. -/
noncomputable def v44471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376059 group7_376059_valid 71 ⟨7, 376059, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 376062. -/
noncomputable def group7Mask376062 : List PatternKey := [⟨7, 376062, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 376062, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376062, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376062, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376062, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376062, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376062, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376062, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376062, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376062, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376062, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376062, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376062, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376062, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376062, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376062, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376062, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376062, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376062, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376062, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376062, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376062, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376062, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376062, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_376062_valid : ∀ k ∈ group7Mask376062, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (376062 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 44472. -/
noncomputable def v44472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 0 ⟨7, 376062, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44473. -/
noncomputable def v44473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 1 ⟨7, 376062, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44474. -/
noncomputable def v44474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 2 ⟨7, 376062, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44475. -/
noncomputable def v44475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 3 ⟨7, 376062, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44476. -/
noncomputable def v44476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 4 ⟨7, 376062, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44477. -/
noncomputable def v44477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 5 ⟨7, 376062, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44478. -/
noncomputable def v44478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 6 ⟨7, 376062, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44479. -/
noncomputable def v44479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 7 ⟨7, 376062, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44480. -/
noncomputable def v44480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 8 ⟨7, 376062, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44481. -/
noncomputable def v44481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 9 ⟨7, 376062, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44482. -/
noncomputable def v44482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 10 ⟨7, 376062, 1, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44483. -/
noncomputable def v44483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 11 ⟨7, 376062, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44484. -/
noncomputable def v44484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 12 ⟨7, 376062, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44485. -/
noncomputable def v44485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 13 ⟨7, 376062, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44486. -/
noncomputable def v44486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 14 ⟨7, 376062, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44487. -/
noncomputable def v44487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 15 ⟨7, 376062, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44488. -/
noncomputable def v44488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 16 ⟨7, 376062, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44489. -/
noncomputable def v44489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 17 ⟨7, 376062, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44490. -/
noncomputable def v44490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 18 ⟨7, 376062, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44491. -/
noncomputable def v44491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 19 ⟨7, 376062, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44492. -/
noncomputable def v44492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 20 ⟨7, 376062, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44493. -/
noncomputable def v44493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 21 ⟨7, 376062, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44494. -/
noncomputable def v44494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 22 ⟨7, 376062, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44495. -/
noncomputable def v44495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 23 ⟨7, 376062, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44496. -/
noncomputable def v44496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 24 ⟨7, 376062, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44497. -/
noncomputable def v44497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 25 ⟨7, 376062, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44498. -/
noncomputable def v44498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 26 ⟨7, 376062, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44499. -/
noncomputable def v44499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 27 ⟨7, 376062, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44500. -/
noncomputable def v44500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 28 ⟨7, 376062, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44501. -/
noncomputable def v44501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 29 ⟨7, 376062, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44502. -/
noncomputable def v44502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 30 ⟨7, 376062, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44503. -/
noncomputable def v44503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 31 ⟨7, 376062, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44504. -/
noncomputable def v44504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 32 ⟨7, 376062, 6, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44505. -/
noncomputable def v44505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 33 ⟨7, 376062, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44506. -/
noncomputable def v44506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 34 ⟨7, 376062, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44507. -/
noncomputable def v44507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 35 ⟨7, 376062, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44508. -/
noncomputable def v44508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 36 ⟨7, 376062, 10, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44509. -/
noncomputable def v44509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 37 ⟨7, 376062, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44510. -/
noncomputable def v44510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 38 ⟨7, 376062, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44511. -/
noncomputable def v44511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 39 ⟨7, 376062, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44512. -/
noncomputable def v44512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 40 ⟨7, 376062, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44513. -/
noncomputable def v44513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 41 ⟨7, 376062, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44514. -/
noncomputable def v44514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 42 ⟨7, 376062, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44515. -/
noncomputable def v44515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 43 ⟨7, 376062, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44516. -/
noncomputable def v44516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 44 ⟨7, 376062, 12, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44517. -/
noncomputable def v44517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376062 group7_376062_valid 45 ⟨7, 376062, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 376063. -/
noncomputable def group7Mask376063 : List PatternKey := [⟨7, 376063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 376063, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376063, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376063, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376063, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376063, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376063, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376063, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376063, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376063, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376063, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376063, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376063, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376063, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376063, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376063, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376063, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376063, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376063, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376063, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376063, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376063, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376063, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376063, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376063, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376063, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376063, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376063, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_376063_valid : ∀ k ∈ group7Mask376063, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (376063 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 44518. -/
noncomputable def v44518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 0 ⟨7, 376063, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44519. -/
noncomputable def v44519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 1 ⟨7, 376063, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44520. -/
noncomputable def v44520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 2 ⟨7, 376063, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44521. -/
noncomputable def v44521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 3 ⟨7, 376063, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44522. -/
noncomputable def v44522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 4 ⟨7, 376063, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44523. -/
noncomputable def v44523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 5 ⟨7, 376063, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44524. -/
noncomputable def v44524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 6 ⟨7, 376063, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44525. -/
noncomputable def v44525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 7 ⟨7, 376063, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44526. -/
noncomputable def v44526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 8 ⟨7, 376063, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44527. -/
noncomputable def v44527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 9 ⟨7, 376063, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44528. -/
noncomputable def v44528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 10 ⟨7, 376063, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44529. -/
noncomputable def v44529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 11 ⟨7, 376063, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44530. -/
noncomputable def v44530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 12 ⟨7, 376063, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44531. -/
noncomputable def v44531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 13 ⟨7, 376063, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44532. -/
noncomputable def v44532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 14 ⟨7, 376063, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44533. -/
noncomputable def v44533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 15 ⟨7, 376063, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44534. -/
noncomputable def v44534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 16 ⟨7, 376063, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44535. -/
noncomputable def v44535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 17 ⟨7, 376063, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44536. -/
noncomputable def v44536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 18 ⟨7, 376063, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44537. -/
noncomputable def v44537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 19 ⟨7, 376063, 1, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44538. -/
noncomputable def v44538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 20 ⟨7, 376063, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44539. -/
noncomputable def v44539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 21 ⟨7, 376063, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44540. -/
noncomputable def v44540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 22 ⟨7, 376063, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44541. -/
noncomputable def v44541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 23 ⟨7, 376063, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44542. -/
noncomputable def v44542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 24 ⟨7, 376063, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44543. -/
noncomputable def v44543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 25 ⟨7, 376063, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44544. -/
noncomputable def v44544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 26 ⟨7, 376063, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44545. -/
noncomputable def v44545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 27 ⟨7, 376063, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44546. -/
noncomputable def v44546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 28 ⟨7, 376063, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44547. -/
noncomputable def v44547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 29 ⟨7, 376063, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44548. -/
noncomputable def v44548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 30 ⟨7, 376063, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44549. -/
noncomputable def v44549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 31 ⟨7, 376063, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44550. -/
noncomputable def v44550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 32 ⟨7, 376063, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44551. -/
noncomputable def v44551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 33 ⟨7, 376063, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44552. -/
noncomputable def v44552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 34 ⟨7, 376063, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44553. -/
noncomputable def v44553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 35 ⟨7, 376063, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44554. -/
noncomputable def v44554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 36 ⟨7, 376063, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44555. -/
noncomputable def v44555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 37 ⟨7, 376063, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44556. -/
noncomputable def v44556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 38 ⟨7, 376063, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44557. -/
noncomputable def v44557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 39 ⟨7, 376063, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44558. -/
noncomputable def v44558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 40 ⟨7, 376063, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44559. -/
noncomputable def v44559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 41 ⟨7, 376063, 6, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44560. -/
noncomputable def v44560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 42 ⟨7, 376063, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44561. -/
noncomputable def v44561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 43 ⟨7, 376063, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44562. -/
noncomputable def v44562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 44 ⟨7, 376063, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44563. -/
noncomputable def v44563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 45 ⟨7, 376063, 10, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44564. -/
noncomputable def v44564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 46 ⟨7, 376063, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44565. -/
noncomputable def v44565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 47 ⟨7, 376063, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44566. -/
noncomputable def v44566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 48 ⟨7, 376063, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44567. -/
noncomputable def v44567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 49 ⟨7, 376063, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44568. -/
noncomputable def v44568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 50 ⟨7, 376063, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44569. -/
noncomputable def v44569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 51 ⟨7, 376063, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44570. -/
noncomputable def v44570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 52 ⟨7, 376063, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44571. -/
noncomputable def v44571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 53 ⟨7, 376063, 12, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44572. -/
noncomputable def v44572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376063 group7_376063_valid 54 ⟨7, 376063, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 376303. -/
noncomputable def group7Mask376303 : List PatternKey := [⟨7, 376303, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 376303, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376303, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376303, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376303, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376303, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376303, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376303, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376303, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376303, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376303, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376303, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376303, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376303, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376303, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376303, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376303, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376303, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376303, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376303, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376303, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376303, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376303, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376303, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376303, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_376303_valid : ∀ k ∈ group7Mask376303, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (376303 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 44573. -/
noncomputable def v44573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376303 group7_376303_valid 0 ⟨7, 376303, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44574. -/
noncomputable def v44574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376303 group7_376303_valid 1 ⟨7, 376303, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44575. -/
noncomputable def v44575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376303 group7_376303_valid 2 ⟨7, 376303, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44576. -/
noncomputable def v44576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376303 group7_376303_valid 3 ⟨7, 376303, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44577. -/
noncomputable def v44577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376303 group7_376303_valid 4 ⟨7, 376303, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44578. -/
noncomputable def v44578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376303 group7_376303_valid 5 ⟨7, 376303, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44579. -/
noncomputable def v44579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376303 group7_376303_valid 6 ⟨7, 376303, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44580. -/
noncomputable def v44580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376303 group7_376303_valid 7 ⟨7, 376303, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44581. -/
noncomputable def v44581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376303 group7_376303_valid 8 ⟨7, 376303, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44582. -/
noncomputable def v44582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376303 group7_376303_valid 9 ⟨7, 376303, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44583. -/
noncomputable def v44583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376303 group7_376303_valid 10 ⟨7, 376303, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44584. -/
noncomputable def v44584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376303 group7_376303_valid 11 ⟨7, 376303, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44585. -/
noncomputable def v44585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376303 group7_376303_valid 12 ⟨7, 376303, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44586. -/
noncomputable def v44586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376303 group7_376303_valid 13 ⟨7, 376303, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44587. -/
noncomputable def v44587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376303 group7_376303_valid 14 ⟨7, 376303, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44588. -/
noncomputable def v44588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376303 group7_376303_valid 15 ⟨7, 376303, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44589. -/
noncomputable def v44589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376303 group7_376303_valid 16 ⟨7, 376303, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44590. -/
noncomputable def v44590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376303 group7_376303_valid 17 ⟨7, 376303, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44591. -/
noncomputable def v44591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376303 group7_376303_valid 18 ⟨7, 376303, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44592. -/
noncomputable def v44592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376303 group7_376303_valid 19 ⟨7, 376303, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44593. -/
noncomputable def v44593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376303 group7_376303_valid 20 ⟨7, 376303, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44594. -/
noncomputable def v44594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376303 group7_376303_valid 21 ⟨7, 376303, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44595. -/
noncomputable def v44595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376303 group7_376303_valid 22 ⟨7, 376303, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44596. -/
noncomputable def v44596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376303 group7_376303_valid 23 ⟨7, 376303, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44597. -/
noncomputable def v44597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376303 group7_376303_valid 24 ⟨7, 376303, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 376310. -/
noncomputable def group7Mask376310 : List PatternKey := [⟨7, 376310, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 376310, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376310, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376310, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376310, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376310, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376310, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376310, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376310, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376310, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376310, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376310, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376310, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376310, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376310, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376310, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376310, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376310, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376310, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376310, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376310, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376310, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376310, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376310, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376310, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376310, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376310, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376310, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376310, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376310, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376310, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376310, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376310, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376310, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376310, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376310, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376310, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_376310_valid : ∀ k ∈ group7Mask376310, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (376310 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 44598. -/
noncomputable def v44598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 0 ⟨7, 376310, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44599. -/
noncomputable def v44599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 1 ⟨7, 376310, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44600. -/
noncomputable def v44600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 2 ⟨7, 376310, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44601. -/
noncomputable def v44601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 3 ⟨7, 376310, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44602. -/
noncomputable def v44602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 4 ⟨7, 376310, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44603. -/
noncomputable def v44603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 5 ⟨7, 376310, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44604. -/
noncomputable def v44604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 6 ⟨7, 376310, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44605. -/
noncomputable def v44605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 7 ⟨7, 376310, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44606. -/
noncomputable def v44606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 8 ⟨7, 376310, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44607. -/
noncomputable def v44607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 9 ⟨7, 376310, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44608. -/
noncomputable def v44608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 10 ⟨7, 376310, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44609. -/
noncomputable def v44609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 11 ⟨7, 376310, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44610. -/
noncomputable def v44610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 12 ⟨7, 376310, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44611. -/
noncomputable def v44611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 13 ⟨7, 376310, 1, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44612. -/
noncomputable def v44612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 14 ⟨7, 376310, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44613. -/
noncomputable def v44613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 15 ⟨7, 376310, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44614. -/
noncomputable def v44614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 16 ⟨7, 376310, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44615. -/
noncomputable def v44615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 17 ⟨7, 376310, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44616. -/
noncomputable def v44616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 18 ⟨7, 376310, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44617. -/
noncomputable def v44617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 19 ⟨7, 376310, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44618. -/
noncomputable def v44618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 20 ⟨7, 376310, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44619. -/
noncomputable def v44619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 21 ⟨7, 376310, 4, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44620. -/
noncomputable def v44620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 22 ⟨7, 376310, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44621. -/
noncomputable def v44621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 23 ⟨7, 376310, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44622. -/
noncomputable def v44622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 24 ⟨7, 376310, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44623. -/
noncomputable def v44623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 25 ⟨7, 376310, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44624. -/
noncomputable def v44624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 26 ⟨7, 376310, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44625. -/
noncomputable def v44625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 27 ⟨7, 376310, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44626. -/
noncomputable def v44626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 28 ⟨7, 376310, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44627. -/
noncomputable def v44627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 29 ⟨7, 376310, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44628. -/
noncomputable def v44628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 30 ⟨7, 376310, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44629. -/
noncomputable def v44629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 31 ⟨7, 376310, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44630. -/
noncomputable def v44630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 32 ⟨7, 376310, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44631. -/
noncomputable def v44631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 33 ⟨7, 376310, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44632. -/
noncomputable def v44632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 34 ⟨7, 376310, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44633. -/
noncomputable def v44633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 35 ⟨7, 376310, 12, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44634. -/
noncomputable def v44634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376310 group7_376310_valid 36 ⟨7, 376310, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 376311. -/
noncomputable def group7Mask376311 : List PatternKey := [⟨7, 376311, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 376311, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376311, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376311, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376311, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376311, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376311, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376311, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376311, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376311, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376311, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376311, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376311, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376311, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376311, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376311, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376311, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376311, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376311, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376311, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376311, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376311, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376311, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_376311_valid : ∀ k ∈ group7Mask376311, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (376311 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 44635. -/
noncomputable def v44635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 0 ⟨7, 376311, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44636. -/
noncomputable def v44636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 1 ⟨7, 376311, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44637. -/
noncomputable def v44637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 2 ⟨7, 376311, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44638. -/
noncomputable def v44638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 3 ⟨7, 376311, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44639. -/
noncomputable def v44639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 4 ⟨7, 376311, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44640. -/
noncomputable def v44640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 5 ⟨7, 376311, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44641. -/
noncomputable def v44641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 6 ⟨7, 376311, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44642. -/
noncomputable def v44642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 7 ⟨7, 376311, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44643. -/
noncomputable def v44643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 8 ⟨7, 376311, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44644. -/
noncomputable def v44644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 9 ⟨7, 376311, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44645. -/
noncomputable def v44645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 10 ⟨7, 376311, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44646. -/
noncomputable def v44646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 11 ⟨7, 376311, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44647. -/
noncomputable def v44647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 12 ⟨7, 376311, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44648. -/
noncomputable def v44648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 13 ⟨7, 376311, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44649. -/
noncomputable def v44649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 14 ⟨7, 376311, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44650. -/
noncomputable def v44650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 15 ⟨7, 376311, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44651. -/
noncomputable def v44651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 16 ⟨7, 376311, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44652. -/
noncomputable def v44652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 17 ⟨7, 376311, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44653. -/
noncomputable def v44653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 18 ⟨7, 376311, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44654. -/
noncomputable def v44654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 19 ⟨7, 376311, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44655. -/
noncomputable def v44655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 20 ⟨7, 376311, 1, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44656. -/
noncomputable def v44656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 21 ⟨7, 376311, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44657. -/
noncomputable def v44657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 22 ⟨7, 376311, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44658. -/
noncomputable def v44658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 23 ⟨7, 376311, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44659. -/
noncomputable def v44659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 24 ⟨7, 376311, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44660. -/
noncomputable def v44660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 25 ⟨7, 376311, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44661. -/
noncomputable def v44661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 26 ⟨7, 376311, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44662. -/
noncomputable def v44662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 27 ⟨7, 376311, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44663. -/
noncomputable def v44663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 28 ⟨7, 376311, 4, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44664. -/
noncomputable def v44664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 29 ⟨7, 376311, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44665. -/
noncomputable def v44665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 30 ⟨7, 376311, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44666. -/
noncomputable def v44666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 31 ⟨7, 376311, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44667. -/
noncomputable def v44667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 32 ⟨7, 376311, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44668. -/
noncomputable def v44668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 33 ⟨7, 376311, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44669. -/
noncomputable def v44669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 34 ⟨7, 376311, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44670. -/
noncomputable def v44670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 35 ⟨7, 376311, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44671. -/
noncomputable def v44671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 36 ⟨7, 376311, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44672. -/
noncomputable def v44672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 37 ⟨7, 376311, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44673. -/
noncomputable def v44673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 38 ⟨7, 376311, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44674. -/
noncomputable def v44674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 39 ⟨7, 376311, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44675. -/
noncomputable def v44675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 40 ⟨7, 376311, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44676. -/
noncomputable def v44676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 41 ⟨7, 376311, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44677. -/
noncomputable def v44677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 42 ⟨7, 376311, 12, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44678. -/
noncomputable def v44678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376311 group7_376311_valid 43 ⟨7, 376311, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 376318. -/
noncomputable def group7Mask376318 : List PatternKey := [⟨7, 376318, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 376318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376318, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376318, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376318, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376318, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376318, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376318, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376318, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376318, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376318, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376318, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376318, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376318, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376318, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376318, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376318, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376318, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_376318_valid : ∀ k ∈ group7Mask376318, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (376318 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 44679. -/
noncomputable def v44679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 0 ⟨7, 376318, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44680. -/
noncomputable def v44680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 1 ⟨7, 376318, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44681. -/
noncomputable def v44681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 2 ⟨7, 376318, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44682. -/
noncomputable def v44682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 3 ⟨7, 376318, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44683. -/
noncomputable def v44683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 4 ⟨7, 376318, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44684. -/
noncomputable def v44684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 5 ⟨7, 376318, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44685. -/
noncomputable def v44685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 6 ⟨7, 376318, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44686. -/
noncomputable def v44686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 7 ⟨7, 376318, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44687. -/
noncomputable def v44687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 8 ⟨7, 376318, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44688. -/
noncomputable def v44688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 9 ⟨7, 376318, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44689. -/
noncomputable def v44689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 10 ⟨7, 376318, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44690. -/
noncomputable def v44690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 11 ⟨7, 376318, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44691. -/
noncomputable def v44691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 12 ⟨7, 376318, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44692. -/
noncomputable def v44692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 13 ⟨7, 376318, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44693. -/
noncomputable def v44693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 14 ⟨7, 376318, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44694. -/
noncomputable def v44694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 15 ⟨7, 376318, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44695. -/
noncomputable def v44695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 16 ⟨7, 376318, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44696. -/
noncomputable def v44696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 17 ⟨7, 376318, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44697. -/
noncomputable def v44697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 18 ⟨7, 376318, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44698. -/
noncomputable def v44698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 19 ⟨7, 376318, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44699. -/
noncomputable def v44699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 20 ⟨7, 376318, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44700. -/
noncomputable def v44700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 21 ⟨7, 376318, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44701. -/
noncomputable def v44701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 22 ⟨7, 376318, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44702. -/
noncomputable def v44702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 23 ⟨7, 376318, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44703. -/
noncomputable def v44703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 24 ⟨7, 376318, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44704. -/
noncomputable def v44704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 25 ⟨7, 376318, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44705. -/
noncomputable def v44705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 26 ⟨7, 376318, 6, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44706. -/
noncomputable def v44706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 27 ⟨7, 376318, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44707. -/
noncomputable def v44707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 28 ⟨7, 376318, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44708. -/
noncomputable def v44708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 29 ⟨7, 376318, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44709. -/
noncomputable def v44709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 30 ⟨7, 376318, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44710. -/
noncomputable def v44710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 31 ⟨7, 376318, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44711. -/
noncomputable def v44711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 32 ⟨7, 376318, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44712. -/
noncomputable def v44712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 33 ⟨7, 376318, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44713. -/
noncomputable def v44713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 34 ⟨7, 376318, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44714. -/
noncomputable def v44714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 35 ⟨7, 376318, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44715. -/
noncomputable def v44715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 36 ⟨7, 376318, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44716. -/
noncomputable def v44716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376318 group7_376318_valid 37 ⟨7, 376318, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 376319. -/
noncomputable def group7Mask376319 : List PatternKey := [⟨7, 376319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 376319, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376319, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376319, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376319, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376319, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376319, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376319, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376319, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376319, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376319, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376319, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376319, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376319, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376319, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376319, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376319, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376319, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376319, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376319, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376319, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376319, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_376319_valid : ∀ k ∈ group7Mask376319, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (376319 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 44717. -/
noncomputable def v44717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 0 ⟨7, 376319, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44718. -/
noncomputable def v44718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 1 ⟨7, 376319, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44719. -/
noncomputable def v44719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 2 ⟨7, 376319, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44720. -/
noncomputable def v44720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 3 ⟨7, 376319, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44721. -/
noncomputable def v44721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 4 ⟨7, 376319, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44722. -/
noncomputable def v44722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 5 ⟨7, 376319, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44723. -/
noncomputable def v44723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 6 ⟨7, 376319, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44724. -/
noncomputable def v44724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 7 ⟨7, 376319, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44725. -/
noncomputable def v44725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 8 ⟨7, 376319, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44726. -/
noncomputable def v44726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 9 ⟨7, 376319, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44727. -/
noncomputable def v44727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 10 ⟨7, 376319, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44728. -/
noncomputable def v44728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 11 ⟨7, 376319, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44729. -/
noncomputable def v44729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 12 ⟨7, 376319, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44730. -/
noncomputable def v44730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 13 ⟨7, 376319, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44731. -/
noncomputable def v44731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 14 ⟨7, 376319, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44732. -/
noncomputable def v44732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 15 ⟨7, 376319, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44733. -/
noncomputable def v44733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 16 ⟨7, 376319, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44734. -/
noncomputable def v44734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 17 ⟨7, 376319, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44735. -/
noncomputable def v44735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 18 ⟨7, 376319, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44736. -/
noncomputable def v44736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 19 ⟨7, 376319, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44737. -/
noncomputable def v44737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 20 ⟨7, 376319, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44738. -/
noncomputable def v44738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 21 ⟨7, 376319, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44739. -/
noncomputable def v44739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 22 ⟨7, 376319, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44740. -/
noncomputable def v44740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 23 ⟨7, 376319, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44741. -/
noncomputable def v44741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 24 ⟨7, 376319, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44742. -/
noncomputable def v44742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 25 ⟨7, 376319, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44743. -/
noncomputable def v44743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 26 ⟨7, 376319, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44744. -/
noncomputable def v44744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 27 ⟨7, 376319, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44745. -/
noncomputable def v44745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 28 ⟨7, 376319, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44746. -/
noncomputable def v44746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 29 ⟨7, 376319, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44747. -/
noncomputable def v44747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 30 ⟨7, 376319, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44748. -/
noncomputable def v44748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 31 ⟨7, 376319, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44749. -/
noncomputable def v44749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 32 ⟨7, 376319, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44750. -/
noncomputable def v44750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 33 ⟨7, 376319, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44751. -/
noncomputable def v44751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 34 ⟨7, 376319, 6, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44752. -/
noncomputable def v44752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 35 ⟨7, 376319, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44753. -/
noncomputable def v44753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 36 ⟨7, 376319, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44754. -/
noncomputable def v44754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 37 ⟨7, 376319, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44755. -/
noncomputable def v44755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 38 ⟨7, 376319, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44756. -/
noncomputable def v44756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 39 ⟨7, 376319, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44757. -/
noncomputable def v44757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 40 ⟨7, 376319, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44758. -/
noncomputable def v44758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 41 ⟨7, 376319, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44759. -/
noncomputable def v44759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 42 ⟨7, 376319, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44760. -/
noncomputable def v44760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 43 ⟨7, 376319, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44761. -/
noncomputable def v44761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 44 ⟨7, 376319, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44762. -/
noncomputable def v44762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376319 group7_376319_valid 45 ⟨7, 376319, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 376830. -/
noncomputable def group7Mask376830 : List PatternKey := [⟨7, 376830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 376830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376830, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376830, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376830, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376830, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376830, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376830, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376830, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376830, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376830, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376830, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376830, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376830, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_376830_valid : ∀ k ∈ group7Mask376830, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (376830 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 44763. -/
noncomputable def v44763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376830 group7_376830_valid 0 ⟨7, 376830, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44764. -/
noncomputable def v44764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376830 group7_376830_valid 1 ⟨7, 376830, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44765. -/
noncomputable def v44765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376830 group7_376830_valid 2 ⟨7, 376830, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44766. -/
noncomputable def v44766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376830 group7_376830_valid 3 ⟨7, 376830, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44767. -/
noncomputable def v44767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376830 group7_376830_valid 4 ⟨7, 376830, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44768. -/
noncomputable def v44768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376830 group7_376830_valid 5 ⟨7, 376830, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44769. -/
noncomputable def v44769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376830 group7_376830_valid 6 ⟨7, 376830, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44770. -/
noncomputable def v44770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376830 group7_376830_valid 7 ⟨7, 376830, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44771. -/
noncomputable def v44771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376830 group7_376830_valid 8 ⟨7, 376830, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44772. -/
noncomputable def v44772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376830 group7_376830_valid 9 ⟨7, 376830, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44773. -/
noncomputable def v44773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376830 group7_376830_valid 10 ⟨7, 376830, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44774. -/
noncomputable def v44774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376830 group7_376830_valid 11 ⟨7, 376830, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44775. -/
noncomputable def v44775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376830 group7_376830_valid 12 ⟨7, 376830, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44776. -/
noncomputable def v44776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376830 group7_376830_valid 13 ⟨7, 376830, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 376831. -/
noncomputable def group7Mask376831 : List PatternKey := [⟨7, 376831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 376831, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376831, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376831, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376831, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376831, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376831, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376831, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376831, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376831, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376831, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376831, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    376831, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_376831_valid : ∀ k ∈ group7Mask376831, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (376831 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 44777. -/
noncomputable def v44777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376831 group7_376831_valid 0 ⟨7, 376831, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44778. -/
noncomputable def v44778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376831 group7_376831_valid 1 ⟨7, 376831, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44779. -/
noncomputable def v44779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376831 group7_376831_valid 2 ⟨7, 376831, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44780. -/
noncomputable def v44780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376831 group7_376831_valid 3 ⟨7, 376831, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44781. -/
noncomputable def v44781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376831 group7_376831_valid 4 ⟨7, 376831, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44782. -/
noncomputable def v44782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376831 group7_376831_valid 5 ⟨7, 376831, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44783. -/
noncomputable def v44783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376831 group7_376831_valid 6 ⟨7, 376831, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44784. -/
noncomputable def v44784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376831 group7_376831_valid 7 ⟨7, 376831, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44785. -/
noncomputable def v44785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376831 group7_376831_valid 8 ⟨7, 376831, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44786. -/
noncomputable def v44786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376831 group7_376831_valid 9 ⟨7, 376831, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44787. -/
noncomputable def v44787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376831 group7_376831_valid 10 ⟨7, 376831, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44788. -/
noncomputable def v44788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376831 group7_376831_valid 11 ⟨7, 376831, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44789. -/
noncomputable def v44789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376831 group7_376831_valid 12 ⟨7, 376831, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44790. -/
noncomputable def v44790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376831 group7_376831_valid 13 ⟨7, 376831, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44791. -/
noncomputable def v44791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376831 group7_376831_valid 14 ⟨7, 376831, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44792. -/
noncomputable def v44792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376831 group7_376831_valid 15 ⟨7, 376831, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44793. -/
noncomputable def v44793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376831 group7_376831_valid 16 ⟨7, 376831, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44794. -/
noncomputable def v44794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask376831 group7_376831_valid 17 ⟨7, 376831, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 377983. -/
noncomputable def group7Mask377983 : List PatternKey := [⟨7, 377983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 377983, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 377983, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    377983, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 377983, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    377983, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 377983, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    377983, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 377983, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_377983_valid : ∀ k ∈ group7Mask377983, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (377983 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 44795. -/
noncomputable def v44795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask377983 group7_377983_valid 0 ⟨7, 377983, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44796. -/
noncomputable def v44796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask377983 group7_377983_valid 1 ⟨7, 377983, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44797. -/
noncomputable def v44797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask377983 group7_377983_valid 2 ⟨7, 377983, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44798. -/
noncomputable def v44798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask377983 group7_377983_valid 3 ⟨7, 377983, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44799. -/
noncomputable def v44799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask377983 group7_377983_valid 4 ⟨7, 377983, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44800. -/
noncomputable def v44800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask377983 group7_377983_valid 5 ⟨7, 377983, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44801. -/
noncomputable def v44801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask377983 group7_377983_valid 6 ⟨7, 377983, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44802. -/
noncomputable def v44802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask377983 group7_377983_valid 7 ⟨7, 377983, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44803. -/
noncomputable def v44803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask377983 group7_377983_valid 8 ⟨7, 377983, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 378106. -/
noncomputable def group7Mask378106 : List PatternKey := [⟨7, 378106, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 378106, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378106, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378106, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378106, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378106, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378106, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378106, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378106, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378106, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378106, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378106, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378106, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378106, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378106, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378106, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378106, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378106, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378106, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_378106_valid : ∀ k ∈ group7Mask378106, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (378106 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 44804. -/
noncomputable def v44804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378106 group7_378106_valid 0 ⟨7, 378106, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44805. -/
noncomputable def v44805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378106 group7_378106_valid 1 ⟨7, 378106, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44806. -/
noncomputable def v44806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378106 group7_378106_valid 2 ⟨7, 378106, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44807. -/
noncomputable def v44807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378106 group7_378106_valid 3 ⟨7, 378106, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44808. -/
noncomputable def v44808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378106 group7_378106_valid 4 ⟨7, 378106, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44809. -/
noncomputable def v44809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378106 group7_378106_valid 5 ⟨7, 378106, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44810. -/
noncomputable def v44810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378106 group7_378106_valid 6 ⟨7, 378106, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44811. -/
noncomputable def v44811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378106 group7_378106_valid 7 ⟨7, 378106, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44812. -/
noncomputable def v44812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378106 group7_378106_valid 8 ⟨7, 378106, 1, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44813. -/
noncomputable def v44813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378106 group7_378106_valid 9 ⟨7, 378106, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44814. -/
noncomputable def v44814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378106 group7_378106_valid 10 ⟨7, 378106, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44815. -/
noncomputable def v44815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378106 group7_378106_valid 11 ⟨7, 378106, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44816. -/
noncomputable def v44816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378106 group7_378106_valid 12 ⟨7, 378106, 6, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44817. -/
noncomputable def v44817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378106 group7_378106_valid 13 ⟨7, 378106, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44818. -/
noncomputable def v44818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378106 group7_378106_valid 14 ⟨7, 378106, 6, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44819. -/
noncomputable def v44819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378106 group7_378106_valid 15 ⟨7, 378106, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44820. -/
noncomputable def v44820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378106 group7_378106_valid 16 ⟨7, 378106, 7, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44821. -/
noncomputable def v44821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378106 group7_378106_valid 17 ⟨7, 378106, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44822. -/
noncomputable def v44822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378106 group7_378106_valid 18 ⟨7, 378106, 14, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 378107. -/
noncomputable def group7Mask378107 : List PatternKey := [⟨7, 378107, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 378107, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378107, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378107, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378107, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378107, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378107, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378107, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378107, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378107, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378107, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378107, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378107, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378107, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378107, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378107, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378107, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378107, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378107, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378107, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378107, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378107, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_378107_valid : ∀ k ∈ group7Mask378107, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (378107 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 44823. -/
noncomputable def v44823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 0 ⟨7, 378107, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44824. -/
noncomputable def v44824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 1 ⟨7, 378107, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44825. -/
noncomputable def v44825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 2 ⟨7, 378107, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44826. -/
noncomputable def v44826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 3 ⟨7, 378107, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44827. -/
noncomputable def v44827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 4 ⟨7, 378107, 0, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44828. -/
noncomputable def v44828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 5 ⟨7, 378107, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44829. -/
noncomputable def v44829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 6 ⟨7, 378107, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44830. -/
noncomputable def v44830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 7 ⟨7, 378107, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44831. -/
noncomputable def v44831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 8 ⟨7, 378107, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44832. -/
noncomputable def v44832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 9 ⟨7, 378107, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44833. -/
noncomputable def v44833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 10 ⟨7, 378107, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44834. -/
noncomputable def v44834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 11 ⟨7, 378107, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44835. -/
noncomputable def v44835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 12 ⟨7, 378107, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44836. -/
noncomputable def v44836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 13 ⟨7, 378107, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44837. -/
noncomputable def v44837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 14 ⟨7, 378107, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44838. -/
noncomputable def v44838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 15 ⟨7, 378107, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44839. -/
noncomputable def v44839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 16 ⟨7, 378107, 1, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44840. -/
noncomputable def v44840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 17 ⟨7, 378107, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44841. -/
noncomputable def v44841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 18 ⟨7, 378107, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44842. -/
noncomputable def v44842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 19 ⟨7, 378107, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44843. -/
noncomputable def v44843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 20 ⟨7, 378107, 3, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44844. -/
noncomputable def v44844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 21 ⟨7, 378107, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44845. -/
noncomputable def v44845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 22 ⟨7, 378107, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44846. -/
noncomputable def v44846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 23 ⟨7, 378107, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44847. -/
noncomputable def v44847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 24 ⟨7, 378107, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44848. -/
noncomputable def v44848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 25 ⟨7, 378107, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44849. -/
noncomputable def v44849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 26 ⟨7, 378107, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44850. -/
noncomputable def v44850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 27 ⟨7, 378107, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44851. -/
noncomputable def v44851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 28 ⟨7, 378107, 6, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44852. -/
noncomputable def v44852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 29 ⟨7, 378107, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44853. -/
noncomputable def v44853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 30 ⟨7, 378107, 6, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44854. -/
noncomputable def v44854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 31 ⟨7, 378107, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44855. -/
noncomputable def v44855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 32 ⟨7, 378107, 7, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44856. -/
noncomputable def v44856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 33 ⟨7, 378107, 7, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44857. -/
noncomputable def v44857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 34 ⟨7, 378107, 7, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44858. -/
noncomputable def v44858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 35 ⟨7, 378107, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44859. -/
noncomputable def v44859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 36 ⟨7, 378107, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44860. -/
noncomputable def v44860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 37 ⟨7, 378107, 14, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44861. -/
noncomputable def v44861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 38 ⟨7, 378107, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44862. -/
noncomputable def v44862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 39 ⟨7, 378107, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44863. -/
noncomputable def v44863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 40 ⟨7, 378107, 15, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44864. -/
noncomputable def v44864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378107 group7_378107_valid 41 ⟨7, 378107, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 378111. -/
noncomputable def group7Mask378111 : List PatternKey := [⟨7, 378111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 378111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378111, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378111, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378111, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378111, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378111, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378111, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378111, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378111, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378111, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378111, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378111, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378111, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378111, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378111, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378111, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378111, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378111, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378111, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378111, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378111, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378111, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378111, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    378111, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_378111_valid : ∀ k ∈ group7Mask378111, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (378111 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 44865. -/
noncomputable def v44865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378111 group7_378111_valid 0 ⟨7, 378111, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44866. -/
noncomputable def v44866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378111 group7_378111_valid 1 ⟨7, 378111, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44867. -/
noncomputable def v44867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378111 group7_378111_valid 2 ⟨7, 378111, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44868. -/
noncomputable def v44868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378111 group7_378111_valid 3 ⟨7, 378111, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44869. -/
noncomputable def v44869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378111 group7_378111_valid 4 ⟨7, 378111, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44870. -/
noncomputable def v44870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378111 group7_378111_valid 5 ⟨7, 378111, 0, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44871. -/
noncomputable def v44871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378111 group7_378111_valid 6 ⟨7, 378111, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44872. -/
noncomputable def v44872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378111 group7_378111_valid 7 ⟨7, 378111, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44873. -/
noncomputable def v44873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378111 group7_378111_valid 8 ⟨7, 378111, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44874. -/
noncomputable def v44874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378111 group7_378111_valid 9 ⟨7, 378111, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44875. -/
noncomputable def v44875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378111 group7_378111_valid 10 ⟨7, 378111, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44876. -/
noncomputable def v44876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378111 group7_378111_valid 11 ⟨7, 378111, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44877. -/
noncomputable def v44877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378111 group7_378111_valid 12 ⟨7, 378111, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44878. -/
noncomputable def v44878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378111 group7_378111_valid 13 ⟨7, 378111, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44879. -/
noncomputable def v44879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378111 group7_378111_valid 14 ⟨7, 378111, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44880. -/
noncomputable def v44880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378111 group7_378111_valid 15 ⟨7, 378111, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44881. -/
noncomputable def v44881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378111 group7_378111_valid 16 ⟨7, 378111, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44882. -/
noncomputable def v44882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378111 group7_378111_valid 17 ⟨7, 378111, 1, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44883. -/
noncomputable def v44883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378111 group7_378111_valid 18 ⟨7, 378111, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44884. -/
noncomputable def v44884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378111 group7_378111_valid 19 ⟨7, 378111, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44885. -/
noncomputable def v44885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378111 group7_378111_valid 20 ⟨7, 378111, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44886. -/
noncomputable def v44886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378111 group7_378111_valid 21 ⟨7, 378111, 6, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44887. -/
noncomputable def v44887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378111 group7_378111_valid 22 ⟨7, 378111, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44888. -/
noncomputable def v44888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378111 group7_378111_valid 23 ⟨7, 378111, 6, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44889. -/
noncomputable def v44889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378111 group7_378111_valid 24 ⟨7, 378111, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44890. -/
noncomputable def v44890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378111 group7_378111_valid 25 ⟨7, 378111, 7, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44891. -/
noncomputable def v44891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378111 group7_378111_valid 26 ⟨7, 378111, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 44892. -/
noncomputable def v44892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask378111 group7_378111_valid 27 ⟨7, 378111, 14, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
end EN.Certificate.SharedKeys
