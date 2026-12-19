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
/-- The canonical keys on 7 active vertices and adjacency mask 39922. -/
noncomputable def group7Mask39922 : List PatternKey := [⟨7, 39922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 39922, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39922, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922,
    1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 1, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 4, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39922, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 39922, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 39922, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39922, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922,
    5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 5, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 6, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39922, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 39922, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 39922, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39922, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922,
    7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 9, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 11, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 11, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_39922_valid : ∀ k ∈ group7Mask39922, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (39922 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 23241. -/
noncomputable def v23241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 0 ⟨7, 39922, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23242. -/
noncomputable def v23242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 1 ⟨7, 39922, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23243. -/
noncomputable def v23243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 2 ⟨7, 39922, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23244. -/
noncomputable def v23244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 3 ⟨7, 39922, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23245. -/
noncomputable def v23245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 4 ⟨7, 39922, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23246. -/
noncomputable def v23246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 5 ⟨7, 39922, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23247. -/
noncomputable def v23247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 6 ⟨7, 39922, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23248. -/
noncomputable def v23248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 7 ⟨7, 39922, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23249. -/
noncomputable def v23249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 8 ⟨7, 39922, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23250. -/
noncomputable def v23250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 9 ⟨7, 39922, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23251. -/
noncomputable def v23251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 10 ⟨7, 39922, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23252. -/
noncomputable def v23252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 11 ⟨7, 39922, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23253. -/
noncomputable def v23253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 12 ⟨7, 39922, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23254. -/
noncomputable def v23254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 13 ⟨7, 39922, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23255. -/
noncomputable def v23255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 14 ⟨7, 39922, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23256. -/
noncomputable def v23256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 15 ⟨7, 39922, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23257. -/
noncomputable def v23257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 16 ⟨7, 39922, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23258. -/
noncomputable def v23258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 17 ⟨7, 39922, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23259. -/
noncomputable def v23259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 18 ⟨7, 39922, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23260. -/
noncomputable def v23260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 19 ⟨7, 39922, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23261. -/
noncomputable def v23261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 20 ⟨7, 39922, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23262. -/
noncomputable def v23262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 21 ⟨7, 39922, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23263. -/
noncomputable def v23263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 22 ⟨7, 39922, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23264. -/
noncomputable def v23264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 23 ⟨7, 39922, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23265. -/
noncomputable def v23265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 24 ⟨7, 39922, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23266. -/
noncomputable def v23266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 25 ⟨7, 39922, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23267. -/
noncomputable def v23267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 26 ⟨7, 39922, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23268. -/
noncomputable def v23268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 27 ⟨7, 39922, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23269. -/
noncomputable def v23269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 28 ⟨7, 39922, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23270. -/
noncomputable def v23270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 29 ⟨7, 39922, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23271. -/
noncomputable def v23271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 30 ⟨7, 39922, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23272. -/
noncomputable def v23272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 31 ⟨7, 39922, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23273. -/
noncomputable def v23273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 32 ⟨7, 39922, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23274. -/
noncomputable def v23274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 33 ⟨7, 39922, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23275. -/
noncomputable def v23275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 34 ⟨7, 39922, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23276. -/
noncomputable def v23276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 35 ⟨7, 39922, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23277. -/
noncomputable def v23277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 36 ⟨7, 39922, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23278. -/
noncomputable def v23278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 37 ⟨7, 39922, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23279. -/
noncomputable def v23279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39922 group7_39922_valid 38 ⟨7, 39922, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 39923. -/
noncomputable def group7Mask39923 : List PatternKey := [⟨7, 39923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 39923, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923,
    0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 0, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 1, 1, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39923, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 39923, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 39923, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39923, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923,
    4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 4, 7, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 4, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39923, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 39923, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 5, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 39923, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39923, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923,
    6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 6, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 7, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39923, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 39923, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 7, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 39923, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39923, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923,
    11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 11,
    15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_39923_valid : ∀ k ∈ group7Mask39923, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (39923 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 23280. -/
noncomputable def v23280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 0 ⟨7, 39923, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23281. -/
noncomputable def v23281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 1 ⟨7, 39923, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23282. -/
noncomputable def v23282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 2 ⟨7, 39923, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23283. -/
noncomputable def v23283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 3 ⟨7, 39923, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23284. -/
noncomputable def v23284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 4 ⟨7, 39923, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23285. -/
noncomputable def v23285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 5 ⟨7, 39923, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23286. -/
noncomputable def v23286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 6 ⟨7, 39923, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23287. -/
noncomputable def v23287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 7 ⟨7, 39923, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23288. -/
noncomputable def v23288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 8 ⟨7, 39923, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23289. -/
noncomputable def v23289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 9 ⟨7, 39923, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23290. -/
noncomputable def v23290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 10 ⟨7, 39923, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23291. -/
noncomputable def v23291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 11 ⟨7, 39923, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23292. -/
noncomputable def v23292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 12 ⟨7, 39923, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23293. -/
noncomputable def v23293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 13 ⟨7, 39923, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23294. -/
noncomputable def v23294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 14 ⟨7, 39923, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23295. -/
noncomputable def v23295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 15 ⟨7, 39923, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23296. -/
noncomputable def v23296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 16 ⟨7, 39923, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23297. -/
noncomputable def v23297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 17 ⟨7, 39923, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23298. -/
noncomputable def v23298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 18 ⟨7, 39923, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23299. -/
noncomputable def v23299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 19 ⟨7, 39923, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23300. -/
noncomputable def v23300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 20 ⟨7, 39923, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23301. -/
noncomputable def v23301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 21 ⟨7, 39923, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23302. -/
noncomputable def v23302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 22 ⟨7, 39923, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23303. -/
noncomputable def v23303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 23 ⟨7, 39923, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23304. -/
noncomputable def v23304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 24 ⟨7, 39923, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23305. -/
noncomputable def v23305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 25 ⟨7, 39923, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23306. -/
noncomputable def v23306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 26 ⟨7, 39923, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23307. -/
noncomputable def v23307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 27 ⟨7, 39923, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23308. -/
noncomputable def v23308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 28 ⟨7, 39923, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23309. -/
noncomputable def v23309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 29 ⟨7, 39923, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23310. -/
noncomputable def v23310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 30 ⟨7, 39923, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23311. -/
noncomputable def v23311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 31 ⟨7, 39923, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23312. -/
noncomputable def v23312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 32 ⟨7, 39923, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23313. -/
noncomputable def v23313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 33 ⟨7, 39923, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23314. -/
noncomputable def v23314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 34 ⟨7, 39923, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23315. -/
noncomputable def v23315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 35 ⟨7, 39923, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23316. -/
noncomputable def v23316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 36 ⟨7, 39923, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23317. -/
noncomputable def v23317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 37 ⟨7, 39923, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23318. -/
noncomputable def v23318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 38 ⟨7, 39923, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23319. -/
noncomputable def v23319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 39 ⟨7, 39923, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23320. -/
noncomputable def v23320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 40 ⟨7, 39923, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23321. -/
noncomputable def v23321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 41 ⟨7, 39923, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23322. -/
noncomputable def v23322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 42 ⟨7, 39923, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23323. -/
noncomputable def v23323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 43 ⟨7, 39923, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23324. -/
noncomputable def v23324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 44 ⟨7, 39923, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23325. -/
noncomputable def v23325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 45 ⟨7, 39923, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23326. -/
noncomputable def v23326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 46 ⟨7, 39923, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23327. -/
noncomputable def v23327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39923 group7_39923_valid 47 ⟨7, 39923, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 39926. -/
noncomputable def group7Mask39926 : List PatternKey := [⟨7, 39926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 39926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39926,
    1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39926, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39926, 1, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39926, 1, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39926, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39926, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 39926, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39926, 4, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 39926, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39926, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39926, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39926, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39926,
    5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39926, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39926, 5, 8, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39926, 5, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39926, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39926, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 39926, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39926, 6, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 39926, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39926, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39926, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39926, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39926,
    8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39926, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39926, 8, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39926, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39926, 9, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39926, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39926, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 39926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39926, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 39926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39926, 12, 15, #[0, 0, 0, 0, 0, 0, 0
    ]⟩]
theorem group7_39926_valid : ∀ k ∈ group7Mask39926, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (39926 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 23328. -/
noncomputable def v23328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 0 ⟨7, 39926, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23329. -/
noncomputable def v23329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 1 ⟨7, 39926, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23330. -/
noncomputable def v23330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 2 ⟨7, 39926, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23331. -/
noncomputable def v23331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 3 ⟨7, 39926, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23332. -/
noncomputable def v23332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 4 ⟨7, 39926, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23333. -/
noncomputable def v23333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 5 ⟨7, 39926, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23334. -/
noncomputable def v23334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 6 ⟨7, 39926, 1, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23335. -/
noncomputable def v23335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 7 ⟨7, 39926, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23336. -/
noncomputable def v23336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 8 ⟨7, 39926, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23337. -/
noncomputable def v23337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 9 ⟨7, 39926, 1, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23338. -/
noncomputable def v23338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 10 ⟨7, 39926, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23339. -/
noncomputable def v23339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 11 ⟨7, 39926, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23340. -/
noncomputable def v23340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 12 ⟨7, 39926, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23341. -/
noncomputable def v23341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 13 ⟨7, 39926, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23342. -/
noncomputable def v23342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 14 ⟨7, 39926, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23343. -/
noncomputable def v23343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 15 ⟨7, 39926, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23344. -/
noncomputable def v23344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 16 ⟨7, 39926, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23345. -/
noncomputable def v23345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 17 ⟨7, 39926, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23346. -/
noncomputable def v23346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 18 ⟨7, 39926, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23347. -/
noncomputable def v23347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 19 ⟨7, 39926, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23348. -/
noncomputable def v23348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 20 ⟨7, 39926, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23349. -/
noncomputable def v23349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 21 ⟨7, 39926, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23350. -/
noncomputable def v23350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 22 ⟨7, 39926, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23351. -/
noncomputable def v23351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 23 ⟨7, 39926, 5, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23352. -/
noncomputable def v23352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 24 ⟨7, 39926, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23353. -/
noncomputable def v23353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 25 ⟨7, 39926, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23354. -/
noncomputable def v23354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 26 ⟨7, 39926, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23355. -/
noncomputable def v23355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 27 ⟨7, 39926, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23356. -/
noncomputable def v23356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 28 ⟨7, 39926, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23357. -/
noncomputable def v23357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 29 ⟨7, 39926, 6, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23358. -/
noncomputable def v23358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 30 ⟨7, 39926, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23359. -/
noncomputable def v23359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 31 ⟨7, 39926, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23360. -/
noncomputable def v23360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 32 ⟨7, 39926, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23361. -/
noncomputable def v23361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 33 ⟨7, 39926, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23362. -/
noncomputable def v23362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 34 ⟨7, 39926, 8, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23363. -/
noncomputable def v23363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 35 ⟨7, 39926, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23364. -/
noncomputable def v23364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 36 ⟨7, 39926, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23365. -/
noncomputable def v23365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 37 ⟨7, 39926, 9, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23366. -/
noncomputable def v23366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 38 ⟨7, 39926, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23367. -/
noncomputable def v23367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 39 ⟨7, 39926, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23368. -/
noncomputable def v23368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 40 ⟨7, 39926, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23369. -/
noncomputable def v23369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39926 group7_39926_valid 41 ⟨7, 39926, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 39927. -/
noncomputable def group7Mask39927 : List PatternKey := [⟨7, 39927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 39927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39927, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927,
    0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 0, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 1, 1, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 39927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 39927, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39927, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927,
    1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 4, 4,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 4, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39927, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 39927, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 4, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 39927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39927, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927,
    5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 6, 6,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 6, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39927, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 39927, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 6, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 39927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39927, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927,
    9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 9, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 11, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 12, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩]
theorem group7_39927_valid : ∀ k ∈ group7Mask39927, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (39927 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 23370. -/
noncomputable def v23370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 0 ⟨7, 39927, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23371. -/
noncomputable def v23371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 1 ⟨7, 39927, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23372. -/
noncomputable def v23372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 2 ⟨7, 39927, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23373. -/
noncomputable def v23373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 3 ⟨7, 39927, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23374. -/
noncomputable def v23374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 4 ⟨7, 39927, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23375. -/
noncomputable def v23375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 5 ⟨7, 39927, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23376. -/
noncomputable def v23376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 6 ⟨7, 39927, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23377. -/
noncomputable def v23377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 7 ⟨7, 39927, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23378. -/
noncomputable def v23378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 8 ⟨7, 39927, 0, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23379. -/
noncomputable def v23379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 9 ⟨7, 39927, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23380. -/
noncomputable def v23380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 10 ⟨7, 39927, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23381. -/
noncomputable def v23381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 11 ⟨7, 39927, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23382. -/
noncomputable def v23382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 12 ⟨7, 39927, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23383. -/
noncomputable def v23383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 13 ⟨7, 39927, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23384. -/
noncomputable def v23384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 14 ⟨7, 39927, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23385. -/
noncomputable def v23385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 15 ⟨7, 39927, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23386. -/
noncomputable def v23386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 16 ⟨7, 39927, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23387. -/
noncomputable def v23387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 17 ⟨7, 39927, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23388. -/
noncomputable def v23388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 18 ⟨7, 39927, 1, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23389. -/
noncomputable def v23389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 19 ⟨7, 39927, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23390. -/
noncomputable def v23390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 20 ⟨7, 39927, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23391. -/
noncomputable def v23391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 21 ⟨7, 39927, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23392. -/
noncomputable def v23392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 22 ⟨7, 39927, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23393. -/
noncomputable def v23393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 23 ⟨7, 39927, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23394. -/
noncomputable def v23394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 24 ⟨7, 39927, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23395. -/
noncomputable def v23395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 25 ⟨7, 39927, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23396. -/
noncomputable def v23396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 26 ⟨7, 39927, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23397. -/
noncomputable def v23397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 27 ⟨7, 39927, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23398. -/
noncomputable def v23398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 28 ⟨7, 39927, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23399. -/
noncomputable def v23399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 29 ⟨7, 39927, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23400. -/
noncomputable def v23400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 30 ⟨7, 39927, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23401. -/
noncomputable def v23401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 31 ⟨7, 39927, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23402. -/
noncomputable def v23402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 32 ⟨7, 39927, 5, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23403. -/
noncomputable def v23403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 33 ⟨7, 39927, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23404. -/
noncomputable def v23404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 34 ⟨7, 39927, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23405. -/
noncomputable def v23405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 35 ⟨7, 39927, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23406. -/
noncomputable def v23406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 36 ⟨7, 39927, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23407. -/
noncomputable def v23407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 37 ⟨7, 39927, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23408. -/
noncomputable def v23408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 38 ⟨7, 39927, 6, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23409. -/
noncomputable def v23409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 39 ⟨7, 39927, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23410. -/
noncomputable def v23410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 40 ⟨7, 39927, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23411. -/
noncomputable def v23411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 41 ⟨7, 39927, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23412. -/
noncomputable def v23412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 42 ⟨7, 39927, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23413. -/
noncomputable def v23413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 43 ⟨7, 39927, 8, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23414. -/
noncomputable def v23414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 44 ⟨7, 39927, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23415. -/
noncomputable def v23415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 45 ⟨7, 39927, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23416. -/
noncomputable def v23416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 46 ⟨7, 39927, 9, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23417. -/
noncomputable def v23417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 47 ⟨7, 39927, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23418. -/
noncomputable def v23418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 48 ⟨7, 39927, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23419. -/
noncomputable def v23419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 49 ⟨7, 39927, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23420. -/
noncomputable def v23420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39927 group7_39927_valid 50 ⟨7, 39927, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 39934. -/
noncomputable def group7Mask39934 : List PatternKey := [⟨7, 39934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 39934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39934, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39934,
    1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39934, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39934, 1, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39934, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39934, 4, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39934, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39934, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 39934, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39934, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 39934, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39934, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39934, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39934, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39934,
    6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39934, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39934, 6, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39934, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39934, 6, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39934, 9, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 39934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39934, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩]
theorem group7_39934_valid : ∀ k ∈ group7Mask39934, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (39934 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 23421. -/
noncomputable def v23421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39934 group7_39934_valid 0 ⟨7, 39934, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23422. -/
noncomputable def v23422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39934 group7_39934_valid 1 ⟨7, 39934, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23423. -/
noncomputable def v23423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39934 group7_39934_valid 2 ⟨7, 39934, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23424. -/
noncomputable def v23424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39934 group7_39934_valid 3 ⟨7, 39934, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23425. -/
noncomputable def v23425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39934 group7_39934_valid 4 ⟨7, 39934, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23426. -/
noncomputable def v23426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39934 group7_39934_valid 5 ⟨7, 39934, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23427. -/
noncomputable def v23427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39934 group7_39934_valid 6 ⟨7, 39934, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23428. -/
noncomputable def v23428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39934 group7_39934_valid 7 ⟨7, 39934, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23429. -/
noncomputable def v23429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39934 group7_39934_valid 8 ⟨7, 39934, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23430. -/
noncomputable def v23430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39934 group7_39934_valid 9 ⟨7, 39934, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23431. -/
noncomputable def v23431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39934 group7_39934_valid 10 ⟨7, 39934, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23432. -/
noncomputable def v23432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39934 group7_39934_valid 11 ⟨7, 39934, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23433. -/
noncomputable def v23433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39934 group7_39934_valid 12 ⟨7, 39934, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23434. -/
noncomputable def v23434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39934 group7_39934_valid 13 ⟨7, 39934, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23435. -/
noncomputable def v23435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39934 group7_39934_valid 14 ⟨7, 39934, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23436. -/
noncomputable def v23436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39934 group7_39934_valid 15 ⟨7, 39934, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23437. -/
noncomputable def v23437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39934 group7_39934_valid 16 ⟨7, 39934, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23438. -/
noncomputable def v23438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39934 group7_39934_valid 17 ⟨7, 39934, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23439. -/
noncomputable def v23439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39934 group7_39934_valid 18 ⟨7, 39934, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23440. -/
noncomputable def v23440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39934 group7_39934_valid 19 ⟨7, 39934, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23441. -/
noncomputable def v23441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39934 group7_39934_valid 20 ⟨7, 39934, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23442. -/
noncomputable def v23442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39934 group7_39934_valid 21 ⟨7, 39934, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23443. -/
noncomputable def v23443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39934 group7_39934_valid 22 ⟨7, 39934, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23444. -/
noncomputable def v23444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39934 group7_39934_valid 23 ⟨7, 39934, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23445. -/
noncomputable def v23445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39934 group7_39934_valid 24 ⟨7, 39934, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23446. -/
noncomputable def v23446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39934 group7_39934_valid 25 ⟨7, 39934, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23447. -/
noncomputable def v23447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39934 group7_39934_valid 26 ⟨7, 39934, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 39935. -/
noncomputable def group7Mask39935 : List PatternKey := [⟨7, 39935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 39935, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39935, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935,
    0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935, 1, 1,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935, 1, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39935, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 39935, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 39935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39935, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935,
    4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935, 4, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935, 5, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 39935, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 39935, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935, 6, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 39935, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    39935, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935,
    9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935, 11,
    12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_39935_valid : ∀ k ∈ group7Mask39935, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (39935 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 23448. -/
noncomputable def v23448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 0 ⟨7, 39935, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23449. -/
noncomputable def v23449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 1 ⟨7, 39935, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23450. -/
noncomputable def v23450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 2 ⟨7, 39935, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23451. -/
noncomputable def v23451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 3 ⟨7, 39935, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23452. -/
noncomputable def v23452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 4 ⟨7, 39935, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23453. -/
noncomputable def v23453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 5 ⟨7, 39935, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23454. -/
noncomputable def v23454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 6 ⟨7, 39935, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23455. -/
noncomputable def v23455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 7 ⟨7, 39935, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23456. -/
noncomputable def v23456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 8 ⟨7, 39935, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23457. -/
noncomputable def v23457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 9 ⟨7, 39935, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23458. -/
noncomputable def v23458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 10 ⟨7, 39935, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23459. -/
noncomputable def v23459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 11 ⟨7, 39935, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23460. -/
noncomputable def v23460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 12 ⟨7, 39935, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23461. -/
noncomputable def v23461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 13 ⟨7, 39935, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23462. -/
noncomputable def v23462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 14 ⟨7, 39935, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23463. -/
noncomputable def v23463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 15 ⟨7, 39935, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23464. -/
noncomputable def v23464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 16 ⟨7, 39935, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23465. -/
noncomputable def v23465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 17 ⟨7, 39935, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23466. -/
noncomputable def v23466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 18 ⟨7, 39935, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23467. -/
noncomputable def v23467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 19 ⟨7, 39935, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23468. -/
noncomputable def v23468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 20 ⟨7, 39935, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23469. -/
noncomputable def v23469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 21 ⟨7, 39935, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23470. -/
noncomputable def v23470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 22 ⟨7, 39935, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23471. -/
noncomputable def v23471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 23 ⟨7, 39935, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23472. -/
noncomputable def v23472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 24 ⟨7, 39935, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23473. -/
noncomputable def v23473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 25 ⟨7, 39935, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23474. -/
noncomputable def v23474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 26 ⟨7, 39935, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23475. -/
noncomputable def v23475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 27 ⟨7, 39935, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23476. -/
noncomputable def v23476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 28 ⟨7, 39935, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23477. -/
noncomputable def v23477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 29 ⟨7, 39935, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23478. -/
noncomputable def v23478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 30 ⟨7, 39935, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23479. -/
noncomputable def v23479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 31 ⟨7, 39935, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23480. -/
noncomputable def v23480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 32 ⟨7, 39935, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23481. -/
noncomputable def v23481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask39935 group7_39935_valid 33 ⟨7, 39935, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 40498. -/
noncomputable def group7Mask40498 : List PatternKey := [⟨7, 40498, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 40498, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40498, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40498, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40498, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40498,
    4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40498, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40498, 4, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40498, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40498, 4, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 40498, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40498, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 40498, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40498, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 40498, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40498, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 40498, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40498, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40498, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_40498_valid : ∀ k ∈ group7Mask40498, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (40498 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 23482. -/
noncomputable def v23482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40498 group7_40498_valid 0 ⟨7, 40498, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23483. -/
noncomputable def v23483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40498 group7_40498_valid 1 ⟨7, 40498, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23484. -/
noncomputable def v23484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40498 group7_40498_valid 2 ⟨7, 40498, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23485. -/
noncomputable def v23485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40498 group7_40498_valid 3 ⟨7, 40498, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23486. -/
noncomputable def v23486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40498 group7_40498_valid 4 ⟨7, 40498, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23487. -/
noncomputable def v23487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40498 group7_40498_valid 5 ⟨7, 40498, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23488. -/
noncomputable def v23488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40498 group7_40498_valid 6 ⟨7, 40498, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23489. -/
noncomputable def v23489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40498 group7_40498_valid 7 ⟨7, 40498, 4, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23490. -/
noncomputable def v23490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40498 group7_40498_valid 8 ⟨7, 40498, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23491. -/
noncomputable def v23491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40498 group7_40498_valid 9 ⟨7, 40498, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23492. -/
noncomputable def v23492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40498 group7_40498_valid 10 ⟨7, 40498, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23493. -/
noncomputable def v23493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40498 group7_40498_valid 11 ⟨7, 40498, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23494. -/
noncomputable def v23494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40498 group7_40498_valid 12 ⟨7, 40498, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23495. -/
noncomputable def v23495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40498 group7_40498_valid 13 ⟨7, 40498, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23496. -/
noncomputable def v23496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40498 group7_40498_valid 14 ⟨7, 40498, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23497. -/
noncomputable def v23497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40498 group7_40498_valid 15 ⟨7, 40498, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23498. -/
noncomputable def v23498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40498 group7_40498_valid 16 ⟨7, 40498, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23499. -/
noncomputable def v23499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40498 group7_40498_valid 17 ⟨7, 40498, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23500. -/
noncomputable def v23500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40498 group7_40498_valid 18 ⟨7, 40498, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 40499. -/
noncomputable def group7Mask40499 : List PatternKey := [⟨7, 40499, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 40499, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40499, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40499, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40499, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40499,
    0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40499, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40499, 1, 4,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40499, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40499, 1, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 40499, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40499, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 40499, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40499, 4, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 40499, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40499, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40499, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40499, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40499,
    9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40499, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40499, 9, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40499, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40499, 11, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 40499, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40499, 15, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩]
theorem group7_40499_valid : ∀ k ∈ group7Mask40499, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (40499 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 23501. -/
noncomputable def v23501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40499 group7_40499_valid 0 ⟨7, 40499, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23502. -/
noncomputable def v23502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40499 group7_40499_valid 1 ⟨7, 40499, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23503. -/
noncomputable def v23503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40499 group7_40499_valid 2 ⟨7, 40499, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23504. -/
noncomputable def v23504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40499 group7_40499_valid 3 ⟨7, 40499, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23505. -/
noncomputable def v23505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40499 group7_40499_valid 4 ⟨7, 40499, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23506. -/
noncomputable def v23506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40499 group7_40499_valid 5 ⟨7, 40499, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23507. -/
noncomputable def v23507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40499 group7_40499_valid 6 ⟨7, 40499, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23508. -/
noncomputable def v23508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40499 group7_40499_valid 7 ⟨7, 40499, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23509. -/
noncomputable def v23509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40499 group7_40499_valid 8 ⟨7, 40499, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23510. -/
noncomputable def v23510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40499 group7_40499_valid 9 ⟨7, 40499, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23511. -/
noncomputable def v23511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40499 group7_40499_valid 10 ⟨7, 40499, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23512. -/
noncomputable def v23512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40499 group7_40499_valid 11 ⟨7, 40499, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23513. -/
noncomputable def v23513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40499 group7_40499_valid 12 ⟨7, 40499, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23514. -/
noncomputable def v23514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40499 group7_40499_valid 13 ⟨7, 40499, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23515. -/
noncomputable def v23515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40499 group7_40499_valid 14 ⟨7, 40499, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23516. -/
noncomputable def v23516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40499 group7_40499_valid 15 ⟨7, 40499, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23517. -/
noncomputable def v23517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40499 group7_40499_valid 16 ⟨7, 40499, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23518. -/
noncomputable def v23518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40499 group7_40499_valid 17 ⟨7, 40499, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23519. -/
noncomputable def v23519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40499 group7_40499_valid 18 ⟨7, 40499, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23520. -/
noncomputable def v23520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40499 group7_40499_valid 19 ⟨7, 40499, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23521. -/
noncomputable def v23521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40499 group7_40499_valid 20 ⟨7, 40499, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23522. -/
noncomputable def v23522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40499 group7_40499_valid 21 ⟨7, 40499, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23523. -/
noncomputable def v23523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40499 group7_40499_valid 22 ⟨7, 40499, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23524. -/
noncomputable def v23524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40499 group7_40499_valid 23 ⟨7, 40499, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23525. -/
noncomputable def v23525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40499 group7_40499_valid 24 ⟨7, 40499, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 40502. -/
noncomputable def group7Mask40502 : List PatternKey := [⟨7, 40502, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 40502, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40502, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40502, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40502, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40502,
    1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40502, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40502, 4, 4,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40502, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40502, 4, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 40502, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40502, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 40502, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40502, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 40502, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40502, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 40502, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40502, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40502, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40502, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40502, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_40502_valid : ∀ k ∈ group7Mask40502, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (40502 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 23526. -/
noncomputable def v23526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40502 group7_40502_valid 0 ⟨7, 40502, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23527. -/
noncomputable def v23527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40502 group7_40502_valid 1 ⟨7, 40502, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23528. -/
noncomputable def v23528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40502 group7_40502_valid 2 ⟨7, 40502, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23529. -/
noncomputable def v23529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40502 group7_40502_valid 3 ⟨7, 40502, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23530. -/
noncomputable def v23530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40502 group7_40502_valid 4 ⟨7, 40502, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23531. -/
noncomputable def v23531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40502 group7_40502_valid 5 ⟨7, 40502, 1, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23532. -/
noncomputable def v23532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40502 group7_40502_valid 6 ⟨7, 40502, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23533. -/
noncomputable def v23533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40502 group7_40502_valid 7 ⟨7, 40502, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23534. -/
noncomputable def v23534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40502 group7_40502_valid 8 ⟨7, 40502, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23535. -/
noncomputable def v23535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40502 group7_40502_valid 9 ⟨7, 40502, 4, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23536. -/
noncomputable def v23536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40502 group7_40502_valid 10 ⟨7, 40502, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23537. -/
noncomputable def v23537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40502 group7_40502_valid 11 ⟨7, 40502, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23538. -/
noncomputable def v23538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40502 group7_40502_valid 12 ⟨7, 40502, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23539. -/
noncomputable def v23539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40502 group7_40502_valid 13 ⟨7, 40502, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23540. -/
noncomputable def v23540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40502 group7_40502_valid 14 ⟨7, 40502, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23541. -/
noncomputable def v23541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40502 group7_40502_valid 15 ⟨7, 40502, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23542. -/
noncomputable def v23542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40502 group7_40502_valid 16 ⟨7, 40502, 9, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23543. -/
noncomputable def v23543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40502 group7_40502_valid 17 ⟨7, 40502, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23544. -/
noncomputable def v23544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40502 group7_40502_valid 18 ⟨7, 40502, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23545. -/
noncomputable def v23545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40502 group7_40502_valid 19 ⟨7, 40502, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23546. -/
noncomputable def v23546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40502 group7_40502_valid 20 ⟨7, 40502, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 40503. -/
noncomputable def group7Mask40503 : List PatternKey := [⟨7, 40503, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 40503, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40503, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40503, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40503, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40503,
    0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40503, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40503, 1, 2,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40503, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40503, 1, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 40503, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40503, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 40503, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40503, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 40503, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40503, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40503, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40503, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40503,
    4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40503, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40503, 9, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40503, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40503, 9, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 40503, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40503, 11, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 40503, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40503, 12, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩]
theorem group7_40503_valid : ∀ k ∈ group7Mask40503, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (40503 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 23547. -/
noncomputable def v23547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40503 group7_40503_valid 0 ⟨7, 40503, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23548. -/
noncomputable def v23548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40503 group7_40503_valid 1 ⟨7, 40503, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23549. -/
noncomputable def v23549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40503 group7_40503_valid 2 ⟨7, 40503, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23550. -/
noncomputable def v23550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40503 group7_40503_valid 3 ⟨7, 40503, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23551. -/
noncomputable def v23551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40503 group7_40503_valid 4 ⟨7, 40503, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23552. -/
noncomputable def v23552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40503 group7_40503_valid 5 ⟨7, 40503, 0, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23553. -/
noncomputable def v23553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40503 group7_40503_valid 6 ⟨7, 40503, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23554. -/
noncomputable def v23554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40503 group7_40503_valid 7 ⟨7, 40503, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23555. -/
noncomputable def v23555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40503 group7_40503_valid 8 ⟨7, 40503, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23556. -/
noncomputable def v23556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40503 group7_40503_valid 9 ⟨7, 40503, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23557. -/
noncomputable def v23557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40503 group7_40503_valid 10 ⟨7, 40503, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23558. -/
noncomputable def v23558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40503 group7_40503_valid 11 ⟨7, 40503, 1, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23559. -/
noncomputable def v23559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40503 group7_40503_valid 12 ⟨7, 40503, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23560. -/
noncomputable def v23560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40503 group7_40503_valid 13 ⟨7, 40503, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23561. -/
noncomputable def v23561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40503 group7_40503_valid 14 ⟨7, 40503, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23562. -/
noncomputable def v23562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40503 group7_40503_valid 15 ⟨7, 40503, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23563. -/
noncomputable def v23563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40503 group7_40503_valid 16 ⟨7, 40503, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23564. -/
noncomputable def v23564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40503 group7_40503_valid 17 ⟨7, 40503, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23565. -/
noncomputable def v23565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40503 group7_40503_valid 18 ⟨7, 40503, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23566. -/
noncomputable def v23566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40503 group7_40503_valid 19 ⟨7, 40503, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23567. -/
noncomputable def v23567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40503 group7_40503_valid 20 ⟨7, 40503, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23568. -/
noncomputable def v23568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40503 group7_40503_valid 21 ⟨7, 40503, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23569. -/
noncomputable def v23569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40503 group7_40503_valid 22 ⟨7, 40503, 9, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23570. -/
noncomputable def v23570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40503 group7_40503_valid 23 ⟨7, 40503, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23571. -/
noncomputable def v23571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40503 group7_40503_valid 24 ⟨7, 40503, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23572. -/
noncomputable def v23572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40503 group7_40503_valid 25 ⟨7, 40503, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23573. -/
noncomputable def v23573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40503 group7_40503_valid 26 ⟨7, 40503, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 40510. -/
noncomputable def group7Mask40510 : List PatternKey := [⟨7, 40510, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 40510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40510, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40510, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40510,
    1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40510, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40510, 4, 5,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40510, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40510, 4, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 40510, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40510, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 40510, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40510, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 40510, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40510, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_40510_valid : ∀ k ∈ group7Mask40510, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (40510 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 23574. -/
noncomputable def v23574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40510 group7_40510_valid 0 ⟨7, 40510, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23575. -/
noncomputable def v23575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40510 group7_40510_valid 1 ⟨7, 40510, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23576. -/
noncomputable def v23576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40510 group7_40510_valid 2 ⟨7, 40510, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23577. -/
noncomputable def v23577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40510 group7_40510_valid 3 ⟨7, 40510, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23578. -/
noncomputable def v23578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40510 group7_40510_valid 4 ⟨7, 40510, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23579. -/
noncomputable def v23579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40510 group7_40510_valid 5 ⟨7, 40510, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23580. -/
noncomputable def v23580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40510 group7_40510_valid 6 ⟨7, 40510, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23581. -/
noncomputable def v23581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40510 group7_40510_valid 7 ⟨7, 40510, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23582. -/
noncomputable def v23582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40510 group7_40510_valid 8 ⟨7, 40510, 4, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23583. -/
noncomputable def v23583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40510 group7_40510_valid 9 ⟨7, 40510, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23584. -/
noncomputable def v23584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40510 group7_40510_valid 10 ⟨7, 40510, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23585. -/
noncomputable def v23585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40510 group7_40510_valid 11 ⟨7, 40510, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23586. -/
noncomputable def v23586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40510 group7_40510_valid 12 ⟨7, 40510, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23587. -/
noncomputable def v23587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40510 group7_40510_valid 13 ⟨7, 40510, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23588. -/
noncomputable def v23588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40510 group7_40510_valid 14 ⟨7, 40510, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23589. -/
noncomputable def v23589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40510 group7_40510_valid 15 ⟨7, 40510, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 40511. -/
noncomputable def group7Mask40511 : List PatternKey := [⟨7, 40511, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 40511, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40511, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40511, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40511, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40511,
    1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40511, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40511, 1, 4, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40511, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40511, 1, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 40511, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40511, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 40511, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40511, 4, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 40511, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40511, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40511, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40511, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40511,
    9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40511, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40511, 11,
    12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_40511_valid : ∀ k ∈ group7Mask40511, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (40511 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 23590. -/
noncomputable def v23590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40511 group7_40511_valid 0 ⟨7, 40511, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23591. -/
noncomputable def v23591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40511 group7_40511_valid 1 ⟨7, 40511, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23592. -/
noncomputable def v23592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40511 group7_40511_valid 2 ⟨7, 40511, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23593. -/
noncomputable def v23593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40511 group7_40511_valid 3 ⟨7, 40511, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23594. -/
noncomputable def v23594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40511 group7_40511_valid 4 ⟨7, 40511, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23595. -/
noncomputable def v23595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40511 group7_40511_valid 5 ⟨7, 40511, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23596. -/
noncomputable def v23596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40511 group7_40511_valid 6 ⟨7, 40511, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23597. -/
noncomputable def v23597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40511 group7_40511_valid 7 ⟨7, 40511, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23598. -/
noncomputable def v23598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40511 group7_40511_valid 8 ⟨7, 40511, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23599. -/
noncomputable def v23599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40511 group7_40511_valid 9 ⟨7, 40511, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23600. -/
noncomputable def v23600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40511 group7_40511_valid 10 ⟨7, 40511, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23601. -/
noncomputable def v23601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40511 group7_40511_valid 11 ⟨7, 40511, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23602. -/
noncomputable def v23602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40511 group7_40511_valid 12 ⟨7, 40511, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23603. -/
noncomputable def v23603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40511 group7_40511_valid 13 ⟨7, 40511, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23604. -/
noncomputable def v23604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40511 group7_40511_valid 14 ⟨7, 40511, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23605. -/
noncomputable def v23605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40511 group7_40511_valid 15 ⟨7, 40511, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23606. -/
noncomputable def v23606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40511 group7_40511_valid 16 ⟨7, 40511, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23607. -/
noncomputable def v23607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40511 group7_40511_valid 17 ⟨7, 40511, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23608. -/
noncomputable def v23608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40511 group7_40511_valid 18 ⟨7, 40511, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23609. -/
noncomputable def v23609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40511 group7_40511_valid 19 ⟨7, 40511, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23610. -/
noncomputable def v23610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40511 group7_40511_valid 20 ⟨7, 40511, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 40562. -/
noncomputable def group7Mask40562 : List PatternKey := [⟨7, 40562, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 40562, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40562, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40562, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40562, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40562,
    1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40562, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40562, 4, 5,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40562, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40562, 4, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 40562, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40562, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 40562, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40562, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 40562, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40562, 15, 15, #[0, 0, 0, 0, 0, 0, 0
    ]⟩]
theorem group7_40562_valid : ∀ k ∈ group7Mask40562, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (40562 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 23611. -/
noncomputable def v23611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40562 group7_40562_valid 0 ⟨7, 40562, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23612. -/
noncomputable def v23612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40562 group7_40562_valid 1 ⟨7, 40562, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23613. -/
noncomputable def v23613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40562 group7_40562_valid 2 ⟨7, 40562, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23614. -/
noncomputable def v23614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40562 group7_40562_valid 3 ⟨7, 40562, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23615. -/
noncomputable def v23615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40562 group7_40562_valid 4 ⟨7, 40562, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23616. -/
noncomputable def v23616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40562 group7_40562_valid 5 ⟨7, 40562, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23617. -/
noncomputable def v23617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40562 group7_40562_valid 6 ⟨7, 40562, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23618. -/
noncomputable def v23618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40562 group7_40562_valid 7 ⟨7, 40562, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23619. -/
noncomputable def v23619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40562 group7_40562_valid 8 ⟨7, 40562, 4, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23620. -/
noncomputable def v23620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40562 group7_40562_valid 9 ⟨7, 40562, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23621. -/
noncomputable def v23621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40562 group7_40562_valid 10 ⟨7, 40562, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23622. -/
noncomputable def v23622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40562 group7_40562_valid 11 ⟨7, 40562, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23623. -/
noncomputable def v23623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40562 group7_40562_valid 12 ⟨7, 40562, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23624. -/
noncomputable def v23624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40562 group7_40562_valid 13 ⟨7, 40562, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23625. -/
noncomputable def v23625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40562 group7_40562_valid 14 ⟨7, 40562, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23626. -/
noncomputable def v23626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40562 group7_40562_valid 15 ⟨7, 40562, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 40563. -/
noncomputable def group7Mask40563 : List PatternKey := [⟨7, 40563, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 40563, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40563, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40563, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40563, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40563,
    1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40563, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40563, 1, 6, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40563, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40563, 1, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 40563, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40563, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 40563, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40563, 4, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 40563, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40563, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40563, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40563, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40563, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40563, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40563, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_40563_valid : ∀ k ∈ group7Mask40563, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (40563 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 23627. -/
noncomputable def v23627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40563 group7_40563_valid 0 ⟨7, 40563, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23628. -/
noncomputable def v23628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40563 group7_40563_valid 1 ⟨7, 40563, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23629. -/
noncomputable def v23629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40563 group7_40563_valid 2 ⟨7, 40563, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23630. -/
noncomputable def v23630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40563 group7_40563_valid 3 ⟨7, 40563, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23631. -/
noncomputable def v23631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40563 group7_40563_valid 4 ⟨7, 40563, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23632. -/
noncomputable def v23632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40563 group7_40563_valid 5 ⟨7, 40563, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23633. -/
noncomputable def v23633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40563 group7_40563_valid 6 ⟨7, 40563, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23634. -/
noncomputable def v23634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40563 group7_40563_valid 7 ⟨7, 40563, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23635. -/
noncomputable def v23635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40563 group7_40563_valid 8 ⟨7, 40563, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23636. -/
noncomputable def v23636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40563 group7_40563_valid 9 ⟨7, 40563, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23637. -/
noncomputable def v23637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40563 group7_40563_valid 10 ⟨7, 40563, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23638. -/
noncomputable def v23638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40563 group7_40563_valid 11 ⟨7, 40563, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23639. -/
noncomputable def v23639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40563 group7_40563_valid 12 ⟨7, 40563, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23640. -/
noncomputable def v23640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40563 group7_40563_valid 13 ⟨7, 40563, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23641. -/
noncomputable def v23641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40563 group7_40563_valid 14 ⟨7, 40563, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23642. -/
noncomputable def v23642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40563 group7_40563_valid 15 ⟨7, 40563, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23643. -/
noncomputable def v23643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40563 group7_40563_valid 16 ⟨7, 40563, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23644. -/
noncomputable def v23644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40563 group7_40563_valid 17 ⟨7, 40563, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23645. -/
noncomputable def v23645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40563 group7_40563_valid 18 ⟨7, 40563, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23646. -/
noncomputable def v23646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40563 group7_40563_valid 19 ⟨7, 40563, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23647. -/
noncomputable def v23647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40563 group7_40563_valid 20 ⟨7, 40563, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 40564. -/
noncomputable def group7Mask40564 : List PatternKey := [⟨7, 40564, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 40564, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40564, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40564, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40564, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40564,
    2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40564, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40564, 4, 4,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40564, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40564, 4, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 40564, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40564, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 40564, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40564, 4, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 40564, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40564, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 40564, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40564, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_40564_valid : ∀ k ∈ group7Mask40564, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (40564 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 23648. -/
noncomputable def v23648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40564 group7_40564_valid 0 ⟨7, 40564, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23649. -/
noncomputable def v23649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40564 group7_40564_valid 1 ⟨7, 40564, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23650. -/
noncomputable def v23650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40564 group7_40564_valid 2 ⟨7, 40564, 2, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23651. -/
noncomputable def v23651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40564 group7_40564_valid 3 ⟨7, 40564, 2, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23652. -/
noncomputable def v23652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40564 group7_40564_valid 4 ⟨7, 40564, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23653. -/
noncomputable def v23653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40564 group7_40564_valid 5 ⟨7, 40564, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23654. -/
noncomputable def v23654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40564 group7_40564_valid 6 ⟨7, 40564, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23655. -/
noncomputable def v23655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40564 group7_40564_valid 7 ⟨7, 40564, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23656. -/
noncomputable def v23656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40564 group7_40564_valid 8 ⟨7, 40564, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23657. -/
noncomputable def v23657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40564 group7_40564_valid 9 ⟨7, 40564, 4, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23658. -/
noncomputable def v23658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40564 group7_40564_valid 10 ⟨7, 40564, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23659. -/
noncomputable def v23659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40564 group7_40564_valid 11 ⟨7, 40564, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23660. -/
noncomputable def v23660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40564 group7_40564_valid 12 ⟨7, 40564, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23661. -/
noncomputable def v23661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40564 group7_40564_valid 13 ⟨7, 40564, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23662. -/
noncomputable def v23662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40564 group7_40564_valid 14 ⟨7, 40564, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23663. -/
noncomputable def v23663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40564 group7_40564_valid 15 ⟨7, 40564, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23664. -/
noncomputable def v23664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40564 group7_40564_valid 16 ⟨7, 40564, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23665. -/
noncomputable def v23665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40564 group7_40564_valid 17 ⟨7, 40564, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 40565. -/
noncomputable def group7Mask40565 : List PatternKey := [⟨7, 40565, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 40565, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40565, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40565, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40565, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40565,
    2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40565, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40565, 2, 6, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40565, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40565, 2, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 40565, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40565, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 40565, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40565, 4, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 40565, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40565, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40565, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40565, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40565,
    4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40565, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40565, 11,
    12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40565, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40565, 12, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_40565_valid : ∀ k ∈ group7Mask40565, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (40565 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 23666. -/
noncomputable def v23666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40565 group7_40565_valid 0 ⟨7, 40565, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23667. -/
noncomputable def v23667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40565 group7_40565_valid 1 ⟨7, 40565, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23668. -/
noncomputable def v23668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40565 group7_40565_valid 2 ⟨7, 40565, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23669. -/
noncomputable def v23669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40565 group7_40565_valid 3 ⟨7, 40565, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23670. -/
noncomputable def v23670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40565 group7_40565_valid 4 ⟨7, 40565, 0, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23671. -/
noncomputable def v23671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40565 group7_40565_valid 5 ⟨7, 40565, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23672. -/
noncomputable def v23672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40565 group7_40565_valid 6 ⟨7, 40565, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23673. -/
noncomputable def v23673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40565 group7_40565_valid 7 ⟨7, 40565, 2, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23674. -/
noncomputable def v23674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40565 group7_40565_valid 8 ⟨7, 40565, 2, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23675. -/
noncomputable def v23675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40565 group7_40565_valid 9 ⟨7, 40565, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23676. -/
noncomputable def v23676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40565 group7_40565_valid 10 ⟨7, 40565, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23677. -/
noncomputable def v23677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40565 group7_40565_valid 11 ⟨7, 40565, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23678. -/
noncomputable def v23678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40565 group7_40565_valid 12 ⟨7, 40565, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23679. -/
noncomputable def v23679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40565 group7_40565_valid 13 ⟨7, 40565, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23680. -/
noncomputable def v23680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40565 group7_40565_valid 14 ⟨7, 40565, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23681. -/
noncomputable def v23681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40565 group7_40565_valid 15 ⟨7, 40565, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23682. -/
noncomputable def v23682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40565 group7_40565_valid 16 ⟨7, 40565, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23683. -/
noncomputable def v23683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40565 group7_40565_valid 17 ⟨7, 40565, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23684. -/
noncomputable def v23684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40565 group7_40565_valid 18 ⟨7, 40565, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23685. -/
noncomputable def v23685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40565 group7_40565_valid 19 ⟨7, 40565, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23686. -/
noncomputable def v23686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40565 group7_40565_valid 20 ⟨7, 40565, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23687. -/
noncomputable def v23687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40565 group7_40565_valid 21 ⟨7, 40565, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23688. -/
noncomputable def v23688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40565 group7_40565_valid 22 ⟨7, 40565, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 40566. -/
noncomputable def group7Mask40566 : List PatternKey := [⟨7, 40566, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 40566, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40566, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566,
    1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 1, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 2, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 40566, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 40566, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 2, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 40566, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40566, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566,
    4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 4, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 4, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 6, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 40566, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 6, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 40566, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 40566, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40566, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566,
    11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 11,
    15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 12, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_40566_valid : ∀ k ∈ group7Mask40566, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (40566 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 23689. -/
noncomputable def v23689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 0 ⟨7, 40566, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23690. -/
noncomputable def v23690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 1 ⟨7, 40566, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23691. -/
noncomputable def v23691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 2 ⟨7, 40566, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23692. -/
noncomputable def v23692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 3 ⟨7, 40566, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23693. -/
noncomputable def v23693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 4 ⟨7, 40566, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23694. -/
noncomputable def v23694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 5 ⟨7, 40566, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23695. -/
noncomputable def v23695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 6 ⟨7, 40566, 1, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23696. -/
noncomputable def v23696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 7 ⟨7, 40566, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23697. -/
noncomputable def v23697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 8 ⟨7, 40566, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23698. -/
noncomputable def v23698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 9 ⟨7, 40566, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23699. -/
noncomputable def v23699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 10 ⟨7, 40566, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23700. -/
noncomputable def v23700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 11 ⟨7, 40566, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23701. -/
noncomputable def v23701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 12 ⟨7, 40566, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23702. -/
noncomputable def v23702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 13 ⟨7, 40566, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23703. -/
noncomputable def v23703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 14 ⟨7, 40566, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23704. -/
noncomputable def v23704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 15 ⟨7, 40566, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23705. -/
noncomputable def v23705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 16 ⟨7, 40566, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23706. -/
noncomputable def v23706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 17 ⟨7, 40566, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23707. -/
noncomputable def v23707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 18 ⟨7, 40566, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23708. -/
noncomputable def v23708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 19 ⟨7, 40566, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23709. -/
noncomputable def v23709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 20 ⟨7, 40566, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23710. -/
noncomputable def v23710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 21 ⟨7, 40566, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23711. -/
noncomputable def v23711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 22 ⟨7, 40566, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23712. -/
noncomputable def v23712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 23 ⟨7, 40566, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23713. -/
noncomputable def v23713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 24 ⟨7, 40566, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23714. -/
noncomputable def v23714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 25 ⟨7, 40566, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23715. -/
noncomputable def v23715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 26 ⟨7, 40566, 6, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23716. -/
noncomputable def v23716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 27 ⟨7, 40566, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23717. -/
noncomputable def v23717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 28 ⟨7, 40566, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23718. -/
noncomputable def v23718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 29 ⟨7, 40566, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23719. -/
noncomputable def v23719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 30 ⟨7, 40566, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23720. -/
noncomputable def v23720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 31 ⟨7, 40566, 9, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23721. -/
noncomputable def v23721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 32 ⟨7, 40566, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23722. -/
noncomputable def v23722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 33 ⟨7, 40566, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23723. -/
noncomputable def v23723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 34 ⟨7, 40566, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23724. -/
noncomputable def v23724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 35 ⟨7, 40566, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23725. -/
noncomputable def v23725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 36 ⟨7, 40566, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23726. -/
noncomputable def v23726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 37 ⟨7, 40566, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23727. -/
noncomputable def v23727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40566 group7_40566_valid 38 ⟨7, 40566, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 40567. -/
noncomputable def group7Mask40567 : List PatternKey := [⟨7, 40567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 40567, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40567, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567,
    0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 0, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 1, 1, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 40567, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 40567, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 40567, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40567, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567,
    2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 2, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 2, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 40567, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 40567, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 4, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 40567, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40567, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567,
    4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 6, 9,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 6, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 9, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 40567, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 40567, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 9, 15, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 40567, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 40567, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40567, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_40567_valid : ∀ k ∈ group7Mask40567, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (40567 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 23728. -/
noncomputable def v23728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 0 ⟨7, 40567, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23729. -/
noncomputable def v23729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 1 ⟨7, 40567, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23730. -/
noncomputable def v23730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 2 ⟨7, 40567, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23731. -/
noncomputable def v23731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 3 ⟨7, 40567, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23732. -/
noncomputable def v23732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 4 ⟨7, 40567, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23733. -/
noncomputable def v23733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 5 ⟨7, 40567, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23734. -/
noncomputable def v23734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 6 ⟨7, 40567, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23735. -/
noncomputable def v23735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 7 ⟨7, 40567, 0, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23736. -/
noncomputable def v23736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 8 ⟨7, 40567, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23737. -/
noncomputable def v23737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 9 ⟨7, 40567, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23738. -/
noncomputable def v23738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 10 ⟨7, 40567, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23739. -/
noncomputable def v23739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 11 ⟨7, 40567, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23740. -/
noncomputable def v23740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 12 ⟨7, 40567, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23741. -/
noncomputable def v23741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 13 ⟨7, 40567, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23742. -/
noncomputable def v23742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 14 ⟨7, 40567, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23743. -/
noncomputable def v23743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 15 ⟨7, 40567, 1, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23744. -/
noncomputable def v23744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 16 ⟨7, 40567, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23745. -/
noncomputable def v23745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 17 ⟨7, 40567, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23746. -/
noncomputable def v23746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 18 ⟨7, 40567, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23747. -/
noncomputable def v23747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 19 ⟨7, 40567, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23748. -/
noncomputable def v23748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 20 ⟨7, 40567, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23749. -/
noncomputable def v23749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 21 ⟨7, 40567, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23750. -/
noncomputable def v23750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 22 ⟨7, 40567, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23751. -/
noncomputable def v23751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 23 ⟨7, 40567, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23752. -/
noncomputable def v23752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 24 ⟨7, 40567, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23753. -/
noncomputable def v23753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 25 ⟨7, 40567, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23754. -/
noncomputable def v23754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 26 ⟨7, 40567, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23755. -/
noncomputable def v23755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 27 ⟨7, 40567, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23756. -/
noncomputable def v23756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 28 ⟨7, 40567, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23757. -/
noncomputable def v23757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 29 ⟨7, 40567, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23758. -/
noncomputable def v23758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 30 ⟨7, 40567, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23759. -/
noncomputable def v23759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 31 ⟨7, 40567, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23760. -/
noncomputable def v23760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 32 ⟨7, 40567, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23761. -/
noncomputable def v23761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 33 ⟨7, 40567, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23762. -/
noncomputable def v23762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 34 ⟨7, 40567, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23763. -/
noncomputable def v23763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 35 ⟨7, 40567, 6, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23764. -/
noncomputable def v23764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 36 ⟨7, 40567, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23765. -/
noncomputable def v23765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 37 ⟨7, 40567, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23766. -/
noncomputable def v23766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 38 ⟨7, 40567, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23767. -/
noncomputable def v23767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 39 ⟨7, 40567, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23768. -/
noncomputable def v23768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 40 ⟨7, 40567, 9, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23769. -/
noncomputable def v23769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 41 ⟨7, 40567, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23770. -/
noncomputable def v23770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 42 ⟨7, 40567, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23771. -/
noncomputable def v23771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 43 ⟨7, 40567, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23772. -/
noncomputable def v23772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 44 ⟨7, 40567, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23773. -/
noncomputable def v23773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 45 ⟨7, 40567, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23774. -/
noncomputable def v23774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 46 ⟨7, 40567, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23775. -/
noncomputable def v23775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40567 group7_40567_valid 47 ⟨7, 40567, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 40572. -/
noncomputable def group7Mask40572 : List PatternKey := [⟨7, 40572, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 40572, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40572, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40572, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40572, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40572,
    2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40572, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40572, 2, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40572, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40572, 4, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 40572, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40572, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 40572, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40572, 4, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 40572, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40572, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40572, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40572, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40572,
    6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40572, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40572, 9, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40572, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40572, 9, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 40572, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40572, 11, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 40572, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40572, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩]
theorem group7_40572_valid : ∀ k ∈ group7Mask40572, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (40572 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 23776. -/
noncomputable def v23776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40572 group7_40572_valid 0 ⟨7, 40572, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23777. -/
noncomputable def v23777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40572 group7_40572_valid 1 ⟨7, 40572, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23778. -/
noncomputable def v23778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40572 group7_40572_valid 2 ⟨7, 40572, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23779. -/
noncomputable def v23779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40572 group7_40572_valid 3 ⟨7, 40572, 2, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23780. -/
noncomputable def v23780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40572 group7_40572_valid 4 ⟨7, 40572, 2, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23781. -/
noncomputable def v23781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40572 group7_40572_valid 5 ⟨7, 40572, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23782. -/
noncomputable def v23782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40572 group7_40572_valid 6 ⟨7, 40572, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23783. -/
noncomputable def v23783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40572 group7_40572_valid 7 ⟨7, 40572, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23784. -/
noncomputable def v23784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40572 group7_40572_valid 8 ⟨7, 40572, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23785. -/
noncomputable def v23785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40572 group7_40572_valid 9 ⟨7, 40572, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23786. -/
noncomputable def v23786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40572 group7_40572_valid 10 ⟨7, 40572, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23787. -/
noncomputable def v23787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40572 group7_40572_valid 11 ⟨7, 40572, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23788. -/
noncomputable def v23788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40572 group7_40572_valid 12 ⟨7, 40572, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23789. -/
noncomputable def v23789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40572 group7_40572_valid 13 ⟨7, 40572, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23790. -/
noncomputable def v23790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40572 group7_40572_valid 14 ⟨7, 40572, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23791. -/
noncomputable def v23791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40572 group7_40572_valid 15 ⟨7, 40572, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23792. -/
noncomputable def v23792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40572 group7_40572_valid 16 ⟨7, 40572, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23793. -/
noncomputable def v23793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40572 group7_40572_valid 17 ⟨7, 40572, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23794. -/
noncomputable def v23794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40572 group7_40572_valid 18 ⟨7, 40572, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23795. -/
noncomputable def v23795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40572 group7_40572_valid 19 ⟨7, 40572, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23796. -/
noncomputable def v23796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40572 group7_40572_valid 20 ⟨7, 40572, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23797. -/
noncomputable def v23797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40572 group7_40572_valid 21 ⟨7, 40572, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23798. -/
noncomputable def v23798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40572 group7_40572_valid 22 ⟨7, 40572, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23799. -/
noncomputable def v23799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40572 group7_40572_valid 23 ⟨7, 40572, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23800. -/
noncomputable def v23800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40572 group7_40572_valid 24 ⟨7, 40572, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23801. -/
noncomputable def v23801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40572 group7_40572_valid 25 ⟨7, 40572, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23802. -/
noncomputable def v23802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40572 group7_40572_valid 26 ⟨7, 40572, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 40573. -/
noncomputable def group7Mask40573 : List PatternKey := [⟨7, 40573, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 40573, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40573, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40573, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40573, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40573,
    0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40573, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40573, 2, 2,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40573, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40573, 2, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 40573, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40573, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 40573, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40573, 2, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 40573, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40573, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40573, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40573, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40573,
    4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40573, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40573, 4, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40573, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40573, 6, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 40573, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40573, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 40573, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40573, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 40573, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40573, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 40573, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40573, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40573, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40573, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40573, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_40573_valid : ∀ k ∈ group7Mask40573, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (40573 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 23803. -/
noncomputable def v23803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 0 ⟨7, 40573, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23804. -/
noncomputable def v23804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 1 ⟨7, 40573, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23805. -/
noncomputable def v23805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 2 ⟨7, 40573, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23806. -/
noncomputable def v23806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 3 ⟨7, 40573, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23807. -/
noncomputable def v23807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 4 ⟨7, 40573, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23808. -/
noncomputable def v23808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 5 ⟨7, 40573, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23809. -/
noncomputable def v23809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 6 ⟨7, 40573, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23810. -/
noncomputable def v23810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 7 ⟨7, 40573, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23811. -/
noncomputable def v23811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 8 ⟨7, 40573, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23812. -/
noncomputable def v23812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 9 ⟨7, 40573, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23813. -/
noncomputable def v23813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 10 ⟨7, 40573, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23814. -/
noncomputable def v23814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 11 ⟨7, 40573, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23815. -/
noncomputable def v23815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 12 ⟨7, 40573, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23816. -/
noncomputable def v23816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 13 ⟨7, 40573, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23817. -/
noncomputable def v23817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 14 ⟨7, 40573, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23818. -/
noncomputable def v23818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 15 ⟨7, 40573, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23819. -/
noncomputable def v23819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 16 ⟨7, 40573, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23820. -/
noncomputable def v23820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 17 ⟨7, 40573, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23821. -/
noncomputable def v23821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 18 ⟨7, 40573, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23822. -/
noncomputable def v23822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 19 ⟨7, 40573, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23823. -/
noncomputable def v23823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 20 ⟨7, 40573, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23824. -/
noncomputable def v23824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 21 ⟨7, 40573, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23825. -/
noncomputable def v23825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 22 ⟨7, 40573, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23826. -/
noncomputable def v23826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 23 ⟨7, 40573, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23827. -/
noncomputable def v23827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 24 ⟨7, 40573, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23828. -/
noncomputable def v23828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 25 ⟨7, 40573, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23829. -/
noncomputable def v23829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 26 ⟨7, 40573, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23830. -/
noncomputable def v23830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 27 ⟨7, 40573, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23831. -/
noncomputable def v23831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 28 ⟨7, 40573, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23832. -/
noncomputable def v23832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 29 ⟨7, 40573, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23833. -/
noncomputable def v23833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 30 ⟨7, 40573, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23834. -/
noncomputable def v23834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 31 ⟨7, 40573, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23835. -/
noncomputable def v23835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 32 ⟨7, 40573, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23836. -/
noncomputable def v23836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40573 group7_40573_valid 33 ⟨7, 40573, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 40574. -/
noncomputable def group7Mask40574 : List PatternKey := [⟨7, 40574, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 40574, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40574, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574,
    1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 2, 2,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 2, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 40574, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 40574, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 2, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 40574, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40574, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574,
    4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 4, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 6, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 40574, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 40574, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 40574, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 40574, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40574, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40574, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_40574_valid : ∀ k ∈ group7Mask40574, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (40574 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 23837. -/
noncomputable def v23837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 0 ⟨7, 40574, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23838. -/
noncomputable def v23838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 1 ⟨7, 40574, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23839. -/
noncomputable def v23839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 2 ⟨7, 40574, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23840. -/
noncomputable def v23840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 3 ⟨7, 40574, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23841. -/
noncomputable def v23841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 4 ⟨7, 40574, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23842. -/
noncomputable def v23842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 5 ⟨7, 40574, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23843. -/
noncomputable def v23843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 6 ⟨7, 40574, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23844. -/
noncomputable def v23844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 7 ⟨7, 40574, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23845. -/
noncomputable def v23845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 8 ⟨7, 40574, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23846. -/
noncomputable def v23846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 9 ⟨7, 40574, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23847. -/
noncomputable def v23847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 10 ⟨7, 40574, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23848. -/
noncomputable def v23848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 11 ⟨7, 40574, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23849. -/
noncomputable def v23849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 12 ⟨7, 40574, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23850. -/
noncomputable def v23850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 13 ⟨7, 40574, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23851. -/
noncomputable def v23851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 14 ⟨7, 40574, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23852. -/
noncomputable def v23852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 15 ⟨7, 40574, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23853. -/
noncomputable def v23853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 16 ⟨7, 40574, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23854. -/
noncomputable def v23854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 17 ⟨7, 40574, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23855. -/
noncomputable def v23855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 18 ⟨7, 40574, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23856. -/
noncomputable def v23856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 19 ⟨7, 40574, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23857. -/
noncomputable def v23857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 20 ⟨7, 40574, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23858. -/
noncomputable def v23858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 21 ⟨7, 40574, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23859. -/
noncomputable def v23859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 22 ⟨7, 40574, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23860. -/
noncomputable def v23860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 23 ⟨7, 40574, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23861. -/
noncomputable def v23861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 24 ⟨7, 40574, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23862. -/
noncomputable def v23862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 25 ⟨7, 40574, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23863. -/
noncomputable def v23863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 26 ⟨7, 40574, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23864. -/
noncomputable def v23864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 27 ⟨7, 40574, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23865. -/
noncomputable def v23865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 28 ⟨7, 40574, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23866. -/
noncomputable def v23866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 29 ⟨7, 40574, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23867. -/
noncomputable def v23867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 30 ⟨7, 40574, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23868. -/
noncomputable def v23868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 31 ⟨7, 40574, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23869. -/
noncomputable def v23869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 32 ⟨7, 40574, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23870. -/
noncomputable def v23870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40574 group7_40574_valid 33 ⟨7, 40574, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 40575. -/
noncomputable def group7Mask40575 : List PatternKey := [⟨7, 40575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 40575, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40575, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575,
    0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 0, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 1, 2, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 40575, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 40575, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 40575, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40575, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575,
    2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 2, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 2, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 40575, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 4, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 40575, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    40575, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575,
    6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 6, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 9, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 40575, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 9, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 40575, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 40575, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 15, 15, #[0, 0, 0, 0, 0, 0, 0
    ]⟩]
theorem group7_40575_valid : ∀ k ∈ group7Mask40575, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (40575 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 23871. -/
noncomputable def v23871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 0 ⟨7, 40575, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23872. -/
noncomputable def v23872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 1 ⟨7, 40575, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23873. -/
noncomputable def v23873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 2 ⟨7, 40575, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23874. -/
noncomputable def v23874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 3 ⟨7, 40575, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23875. -/
noncomputable def v23875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 4 ⟨7, 40575, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23876. -/
noncomputable def v23876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 5 ⟨7, 40575, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23877. -/
noncomputable def v23877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 6 ⟨7, 40575, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23878. -/
noncomputable def v23878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 7 ⟨7, 40575, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23879. -/
noncomputable def v23879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 8 ⟨7, 40575, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23880. -/
noncomputable def v23880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 9 ⟨7, 40575, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23881. -/
noncomputable def v23881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 10 ⟨7, 40575, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23882. -/
noncomputable def v23882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 11 ⟨7, 40575, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23883. -/
noncomputable def v23883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 12 ⟨7, 40575, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23884. -/
noncomputable def v23884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 13 ⟨7, 40575, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23885. -/
noncomputable def v23885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 14 ⟨7, 40575, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23886. -/
noncomputable def v23886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 15 ⟨7, 40575, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23887. -/
noncomputable def v23887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 16 ⟨7, 40575, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23888. -/
noncomputable def v23888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 17 ⟨7, 40575, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23889. -/
noncomputable def v23889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 18 ⟨7, 40575, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23890. -/
noncomputable def v23890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 19 ⟨7, 40575, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23891. -/
noncomputable def v23891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 20 ⟨7, 40575, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23892. -/
noncomputable def v23892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 21 ⟨7, 40575, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23893. -/
noncomputable def v23893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 22 ⟨7, 40575, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23894. -/
noncomputable def v23894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 23 ⟨7, 40575, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23895. -/
noncomputable def v23895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 24 ⟨7, 40575, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23896. -/
noncomputable def v23896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 25 ⟨7, 40575, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23897. -/
noncomputable def v23897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 26 ⟨7, 40575, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23898. -/
noncomputable def v23898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 27 ⟨7, 40575, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23899. -/
noncomputable def v23899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 28 ⟨7, 40575, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23900. -/
noncomputable def v23900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 29 ⟨7, 40575, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23901. -/
noncomputable def v23901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 30 ⟨7, 40575, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23902. -/
noncomputable def v23902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 31 ⟨7, 40575, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23903. -/
noncomputable def v23903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 32 ⟨7, 40575, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23904. -/
noncomputable def v23904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 33 ⟨7, 40575, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23905. -/
noncomputable def v23905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 34 ⟨7, 40575, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23906. -/
noncomputable def v23906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 35 ⟨7, 40575, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23907. -/
noncomputable def v23907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 36 ⟨7, 40575, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23908. -/
noncomputable def v23908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 37 ⟨7, 40575, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23909. -/
noncomputable def v23909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 38 ⟨7, 40575, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23910. -/
noncomputable def v23910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 39 ⟨7, 40575, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23911. -/
noncomputable def v23911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 40 ⟨7, 40575, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 23912. -/
noncomputable def v23912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask40575 group7_40575_valid 41 ⟨7, 40575, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
end EN.Certificate.SharedKeys
