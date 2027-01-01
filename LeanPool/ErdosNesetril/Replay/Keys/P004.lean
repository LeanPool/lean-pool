/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The verified pattern and serialization equality for canonical key entry 01272. -/
noncomputable def v01272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 0 ⟨5, 62, 1, 1, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01273. -/
noncomputable def v01273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 1 ⟨5, 62, 1, 1, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01274. -/
noncomputable def v01274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 2 ⟨5, 62, 1, 1, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01275. -/
noncomputable def v01275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 3 ⟨5, 62, 1, 1, #[0, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01276. -/
noncomputable def v01276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 4 ⟨5, 62, 1, 1, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01277. -/
noncomputable def v01277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 5 ⟨5, 62, 1, 1, #[0, 0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01278. -/
noncomputable def v01278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 6 ⟨5, 62, 1, 1, #[0, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01279. -/
noncomputable def v01279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 7 ⟨5, 62, 1, 1, #[0, 0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01280. -/
noncomputable def v01280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 8 ⟨5, 62, 1, 1, #[0, 0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01281. -/
noncomputable def v01281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 9 ⟨5, 62, 1, 1, #[0, 0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01282. -/
noncomputable def v01282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 10 ⟨5, 62, 1, 1, #[0, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01283. -/
noncomputable def v01283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 11 ⟨5, 62, 1, 1, #[0, 1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01284. -/
noncomputable def v01284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 12 ⟨5, 62, 1, 1, #[0, 1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01285. -/
noncomputable def v01285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 13 ⟨5, 62, 1, 1, #[0, 1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01286. -/
noncomputable def v01286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 14 ⟨5, 62, 1, 1, #[0, 2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01287. -/
noncomputable def v01287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 15 ⟨5, 62, 1, 1, #[1, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01288. -/
noncomputable def v01288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 16 ⟨5, 62, 1, 1, #[1, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01289. -/
noncomputable def v01289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 17 ⟨5, 62, 1, 1, #[1, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01290. -/
noncomputable def v01290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 18 ⟨5, 62, 1, 1, #[1, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01291. -/
noncomputable def v01291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 19 ⟨5, 62, 1, 1, #[1, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01292. -/
noncomputable def v01292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 20 ⟨5, 62, 1, 1, #[2, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01293. -/
noncomputable def v01293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 21 ⟨5, 62, 1, 2, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01294. -/
noncomputable def v01294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 22 ⟨5, 62, 1, 2, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01295. -/
noncomputable def v01295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 23 ⟨5, 62, 1, 2, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01296. -/
noncomputable def v01296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 24 ⟨5, 62, 1, 2, #[0, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01297. -/
noncomputable def v01297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 25 ⟨5, 62, 1, 2, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01298. -/
noncomputable def v01298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 26 ⟨5, 62, 1, 2, #[0, 0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01299. -/
noncomputable def v01299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 27 ⟨5, 62, 1, 2, #[0, 0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01300. -/
noncomputable def v01300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 28 ⟨5, 62, 1, 2, #[0, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01301. -/
noncomputable def v01301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 29 ⟨5, 62, 1, 2, #[0, 1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01302. -/
noncomputable def v01302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 30 ⟨5, 62, 1, 2, #[0, 1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01303. -/
noncomputable def v01303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 31 ⟨5, 62, 1, 2, #[0, 2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01304. -/
noncomputable def v01304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 32 ⟨5, 62, 1, 2, #[1, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01305. -/
noncomputable def v01305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 33 ⟨5, 62, 1, 2, #[1, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01306. -/
noncomputable def v01306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 34 ⟨5, 62, 1, 2, #[1, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01307. -/
noncomputable def v01307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 35 ⟨5, 62, 1, 2, #[1, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01308. -/
noncomputable def v01308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 36 ⟨5, 62, 1, 2, #[2, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01309. -/
noncomputable def v01309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 37 ⟨5, 62, 1, 3, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01310. -/
noncomputable def v01310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 38 ⟨5, 62, 1, 3, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01311. -/
noncomputable def v01311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 39 ⟨5, 62, 1, 3, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01312. -/
noncomputable def v01312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 40 ⟨5, 62, 1, 3, #[0, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01313. -/
noncomputable def v01313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 41 ⟨5, 62, 1, 3, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01314. -/
noncomputable def v01314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 42 ⟨5, 62, 1, 3, #[0, 0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01315. -/
noncomputable def v01315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 43 ⟨5, 62, 1, 3, #[0, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01316. -/
noncomputable def v01316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 44 ⟨5, 62, 1, 3, #[0, 0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01317. -/
noncomputable def v01317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 45 ⟨5, 62, 1, 3, #[0, 0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01318. -/
noncomputable def v01318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 46 ⟨5, 62, 1, 3, #[0, 0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01319. -/
noncomputable def v01319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 47 ⟨5, 62, 1, 3, #[0, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01320. -/
noncomputable def v01320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 48 ⟨5, 62, 1, 3, #[0, 1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01321. -/
noncomputable def v01321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 49 ⟨5, 62, 1, 3, #[0, 1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01322. -/
noncomputable def v01322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 50 ⟨5, 62, 1, 3, #[0, 1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01323. -/
noncomputable def v01323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 51 ⟨5, 62, 1, 3, #[0, 2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01324. -/
noncomputable def v01324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 52 ⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01325. -/
noncomputable def v01325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 53 ⟨5, 62, 1, 3, #[1, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01326. -/
noncomputable def v01326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 54 ⟨5, 62, 1, 3, #[1, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01327. -/
noncomputable def v01327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 55 ⟨5, 62, 1, 3, #[1, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01328. -/
noncomputable def v01328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 56 ⟨5, 62, 1, 3, #[1, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01329. -/
noncomputable def v01329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 57 ⟨5, 62, 1, 3, #[2, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01330. -/
noncomputable def v01330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 58 ⟨5, 62, 1, 4, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01331. -/
noncomputable def v01331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 59 ⟨5, 62, 1, 4, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01332. -/
noncomputable def v01332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 60 ⟨5, 62, 1, 4, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01333. -/
noncomputable def v01333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 61 ⟨5, 62, 1, 4, #[0, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01334. -/
noncomputable def v01334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 62 ⟨5, 62, 1, 4, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01335. -/
noncomputable def v01335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 63 ⟨5, 62, 1, 4, #[0, 0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01336. -/
noncomputable def v01336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 64 ⟨5, 62, 1, 4, #[0, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01337. -/
noncomputable def v01337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 65 ⟨5, 62, 1, 4, #[0, 0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01338. -/
noncomputable def v01338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 66 ⟨5, 62, 1, 4, #[0, 0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01339. -/
noncomputable def v01339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 67 ⟨5, 62, 1, 4, #[0, 0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01340. -/
noncomputable def v01340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 68 ⟨5, 62, 1, 4, #[0, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01341. -/
noncomputable def v01341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 69 ⟨5, 62, 1, 4, #[0, 1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01342. -/
noncomputable def v01342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 70 ⟨5, 62, 1, 4, #[0, 1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01343. -/
noncomputable def v01343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 71 ⟨5, 62, 1, 4, #[0, 1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01344. -/
noncomputable def v01344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 72 ⟨5, 62, 1, 4, #[0, 2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01345. -/
noncomputable def v01345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 73 ⟨5, 62, 1, 4, #[1, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01346. -/
noncomputable def v01346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 74 ⟨5, 62, 1, 4, #[1, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01347. -/
noncomputable def v01347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 75 ⟨5, 62, 1, 4, #[1, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01348. -/
noncomputable def v01348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 76 ⟨5, 62, 1, 4, #[1, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01349. -/
noncomputable def v01349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 77 ⟨5, 62, 1, 4, #[1, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01350. -/
noncomputable def v01350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 78 ⟨5, 62, 1, 4, #[2, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01351. -/
noncomputable def v01351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 79 ⟨5, 62, 1, 5, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01352. -/
noncomputable def v01352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 80 ⟨5, 62, 1, 5, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01353. -/
noncomputable def v01353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 81 ⟨5, 62, 1, 5, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01354. -/
noncomputable def v01354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 82 ⟨5, 62, 1, 5, #[0, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01355. -/
noncomputable def v01355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 83 ⟨5, 62, 1, 5, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01356. -/
noncomputable def v01356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 84 ⟨5, 62, 1, 5, #[0, 0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01357. -/
noncomputable def v01357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 85 ⟨5, 62, 1, 5, #[0, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01358. -/
noncomputable def v01358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 86 ⟨5, 62, 1, 5, #[0, 0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01359. -/
noncomputable def v01359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 87 ⟨5, 62, 1, 5, #[0, 0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01360. -/
noncomputable def v01360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 88 ⟨5, 62, 1, 5, #[0, 0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01361. -/
noncomputable def v01361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 89 ⟨5, 62, 1, 5, #[0, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01362. -/
noncomputable def v01362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 90 ⟨5, 62, 1, 5, #[0, 1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01363. -/
noncomputable def v01363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 91 ⟨5, 62, 1, 5, #[0, 1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01364. -/
noncomputable def v01364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 92 ⟨5, 62, 1, 5, #[0, 1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01365. -/
noncomputable def v01365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 93 ⟨5, 62, 1, 5, #[0, 2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01366. -/
noncomputable def v01366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 94 ⟨5, 62, 1, 5, #[1, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01367. -/
noncomputable def v01367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 95 ⟨5, 62, 1, 5, #[1, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01368. -/
noncomputable def v01368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 96 ⟨5, 62, 1, 5, #[1, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01369. -/
noncomputable def v01369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 97 ⟨5, 62, 1, 5, #[1, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01370. -/
noncomputable def v01370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 98 ⟨5, 62, 1, 5, #[1, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01371. -/
noncomputable def v01371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 99 ⟨5, 62, 1, 5, #[2, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01372. -/
noncomputable def v01372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 100 ⟨5, 62, 3, 3, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01373. -/
noncomputable def v01373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 101 ⟨5, 62, 3, 3, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01374. -/
noncomputable def v01374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 102 ⟨5, 62, 3, 3, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01375. -/
noncomputable def v01375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 103 ⟨5, 62, 3, 3, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01376. -/
noncomputable def v01376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 104 ⟨5, 62, 3, 3, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01377. -/
noncomputable def v01377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 105 ⟨5, 62, 3, 3, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01378. -/
noncomputable def v01378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 106 ⟨5, 62, 3, 3, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01379. -/
noncomputable def v01379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 107 ⟨5, 62, 3, 3, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01380. -/
noncomputable def v01380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 108 ⟨5, 62, 3, 3, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01381. -/
noncomputable def v01381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 109 ⟨5, 62, 3, 3, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01382. -/
noncomputable def v01382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 110 ⟨5, 62, 3, 3, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01383. -/
noncomputable def v01383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 111 ⟨5, 62, 3, 3, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01384. -/
noncomputable def v01384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 112 ⟨5, 62, 3, 3, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01385. -/
noncomputable def v01385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 113 ⟨5, 62, 3, 3, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01386. -/
noncomputable def v01386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 114 ⟨5, 62, 3, 3, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01387. -/
noncomputable def v01387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 115 ⟨5, 62, 3, 3, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01388. -/
noncomputable def v01388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 116 ⟨5, 62, 3, 4, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01389. -/
noncomputable def v01389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 117 ⟨5, 62, 3, 4, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01390. -/
noncomputable def v01390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 118 ⟨5, 62, 3, 4, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01391. -/
noncomputable def v01391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 119 ⟨5, 62, 3, 4, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01392. -/
noncomputable def v01392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 120 ⟨5, 62, 3, 4, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01393. -/
noncomputable def v01393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 121 ⟨5, 62, 3, 4, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01394. -/
noncomputable def v01394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 122 ⟨5, 62, 3, 4, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01395. -/
noncomputable def v01395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 123 ⟨5, 62, 3, 4, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01396. -/
noncomputable def v01396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 124 ⟨5, 62, 3, 4, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01397. -/
noncomputable def v01397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 125 ⟨5, 62, 3, 4, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01398. -/
noncomputable def v01398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 126 ⟨5, 62, 3, 4, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01399. -/
noncomputable def v01399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 127 ⟨5, 62, 3, 4, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01400. -/
noncomputable def v01400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 128 ⟨5, 62, 3, 4, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01401. -/
noncomputable def v01401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 129 ⟨5, 62, 3, 4, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01402. -/
noncomputable def v01402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 130 ⟨5, 62, 3, 4, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01403. -/
noncomputable def v01403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 131 ⟨5, 62, 3, 4, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01404. -/
noncomputable def v01404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 132 ⟨5, 62, 3, 4, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01405. -/
noncomputable def v01405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 133 ⟨5, 62, 3, 4, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01406. -/
noncomputable def v01406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 134 ⟨5, 62, 3, 4, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01407. -/
noncomputable def v01407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 135 ⟨5, 62, 3, 4, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01408. -/
noncomputable def v01408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 136 ⟨5, 62, 3, 4, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01409. -/
noncomputable def v01409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 137 ⟨5, 62, 4, 4, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01410. -/
noncomputable def v01410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 138 ⟨5, 62, 4, 4, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01411. -/
noncomputable def v01411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 139 ⟨5, 62, 4, 4, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01412. -/
noncomputable def v01412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 140 ⟨5, 62, 4, 4, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01413. -/
noncomputable def v01413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 141 ⟨5, 62, 4, 4, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01414. -/
noncomputable def v01414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 142 ⟨5, 62, 4, 4, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01415. -/
noncomputable def v01415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 143 ⟨5, 62, 4, 4, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01416. -/
noncomputable def v01416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 144 ⟨5, 62, 4, 4, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01417. -/
noncomputable def v01417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 145 ⟨5, 62, 4, 4, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01418. -/
noncomputable def v01418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 146 ⟨5, 62, 4, 4, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01419. -/
noncomputable def v01419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 147 ⟨5, 62, 4, 4, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01420. -/
noncomputable def v01420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 148 ⟨5, 62, 4, 4, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01421. -/
noncomputable def v01421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 149 ⟨5, 62, 4, 4, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01422. -/
noncomputable def v01422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 150 ⟨5, 62, 4, 4, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01423. -/
noncomputable def v01423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 151 ⟨5, 62, 4, 4, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01424. -/
noncomputable def v01424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 152 ⟨5, 62, 4, 4, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01425. -/
noncomputable def v01425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 153 ⟨5, 62, 4, 4, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01426. -/
noncomputable def v01426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 154 ⟨5, 62, 4, 4, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01427. -/
noncomputable def v01427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 155 ⟨5, 62, 4, 4, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01428. -/
noncomputable def v01428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 156 ⟨5, 62, 4, 4, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01429. -/
noncomputable def v01429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 157 ⟨5, 62, 4, 4, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01430. -/
noncomputable def v01430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 158 ⟨5, 62, 4, 5, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01431. -/
noncomputable def v01431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 159 ⟨5, 62, 4, 5, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01432. -/
noncomputable def v01432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 160 ⟨5, 62, 4, 5, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01433. -/
noncomputable def v01433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 161 ⟨5, 62, 4, 5, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01434. -/
noncomputable def v01434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 162 ⟨5, 62, 4, 5, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01435. -/
noncomputable def v01435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 163 ⟨5, 62, 4, 5, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01436. -/
noncomputable def v01436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 164 ⟨5, 62, 4, 5, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01437. -/
noncomputable def v01437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 165 ⟨5, 62, 4, 5, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01438. -/
noncomputable def v01438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 166 ⟨5, 62, 4, 5, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01439. -/
noncomputable def v01439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 167 ⟨5, 62, 4, 5, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01440. -/
noncomputable def v01440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 168 ⟨5, 62, 4, 5, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01441. -/
noncomputable def v01441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 169 ⟨5, 62, 4, 5, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01442. -/
noncomputable def v01442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 170 ⟨5, 62, 4, 5, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01443. -/
noncomputable def v01443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 171 ⟨5, 62, 4, 5, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01444. -/
noncomputable def v01444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 172 ⟨5, 62, 4, 5, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01445. -/
noncomputable def v01445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys62
    EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid 173 ⟨5, 62, 4, 5, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01446. -/
noncomputable def v01446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 0 ⟨5, 63, 0, 0, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01447. -/
noncomputable def v01447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 1 ⟨5, 63, 0, 0, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01448. -/
noncomputable def v01448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 2 ⟨5, 63, 0, 0, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01449. -/
noncomputable def v01449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 3 ⟨5, 63, 0, 0, #[0, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01450. -/
noncomputable def v01450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 4 ⟨5, 63, 0, 0, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01451. -/
noncomputable def v01451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 5 ⟨5, 63, 0, 0, #[0, 0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01452. -/
noncomputable def v01452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 6 ⟨5, 63, 0, 0, #[0, 0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01453. -/
noncomputable def v01453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 7 ⟨5, 63, 0, 0, #[0, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01454. -/
noncomputable def v01454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 8 ⟨5, 63, 0, 0, #[0, 1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01455. -/
noncomputable def v01455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 9 ⟨5, 63, 0, 0, #[0, 1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01456. -/
noncomputable def v01456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 10 ⟨5, 63, 0, 0, #[0, 2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01457. -/
noncomputable def v01457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 11 ⟨5, 63, 0, 0, #[1, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01458. -/
noncomputable def v01458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 12 ⟨5, 63, 0, 0, #[1, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01459. -/
noncomputable def v01459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 13 ⟨5, 63, 0, 0, #[1, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01460. -/
noncomputable def v01460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 14 ⟨5, 63, 0, 0, #[1, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01461. -/
noncomputable def v01461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 15 ⟨5, 63, 0, 0, #[2, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01462. -/
noncomputable def v01462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 16 ⟨5, 63, 0, 1, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01463. -/
noncomputable def v01463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 17 ⟨5, 63, 0, 1, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01464. -/
noncomputable def v01464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 18 ⟨5, 63, 0, 1, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01465. -/
noncomputable def v01465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 19 ⟨5, 63, 0, 1, #[0, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01466. -/
noncomputable def v01466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 20 ⟨5, 63, 0, 1, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01467. -/
noncomputable def v01467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 21 ⟨5, 63, 0, 1, #[0, 0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01468. -/
noncomputable def v01468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 22 ⟨5, 63, 0, 1, #[0, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01469. -/
noncomputable def v01469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 23 ⟨5, 63, 0, 1, #[0, 0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01470. -/
noncomputable def v01470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 24 ⟨5, 63, 0, 1, #[0, 0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01471. -/
noncomputable def v01471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 25 ⟨5, 63, 0, 1, #[0, 0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01472. -/
noncomputable def v01472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 26 ⟨5, 63, 0, 1, #[0, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01473. -/
noncomputable def v01473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 27 ⟨5, 63, 0, 1, #[0, 1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01474. -/
noncomputable def v01474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 28 ⟨5, 63, 0, 1, #[0, 1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01475. -/
noncomputable def v01475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 29 ⟨5, 63, 0, 1, #[0, 1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01476. -/
noncomputable def v01476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 30 ⟨5, 63, 0, 1, #[0, 2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01477. -/
noncomputable def v01477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 31 ⟨5, 63, 0, 1, #[1, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01478. -/
noncomputable def v01478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 32 ⟨5, 63, 0, 1, #[1, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01479. -/
noncomputable def v01479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 33 ⟨5, 63, 0, 1, #[1, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01480. -/
noncomputable def v01480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 34 ⟨5, 63, 0, 1, #[1, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01481. -/
noncomputable def v01481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 35 ⟨5, 63, 0, 1, #[1, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01482. -/
noncomputable def v01482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 36 ⟨5, 63, 0, 1, #[2, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01483. -/
noncomputable def v01483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 37 ⟨5, 63, 0, 3, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01484. -/
noncomputable def v01484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 38 ⟨5, 63, 0, 3, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01485. -/
noncomputable def v01485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 39 ⟨5, 63, 0, 3, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01486. -/
noncomputable def v01486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 40 ⟨5, 63, 0, 3, #[0, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01487. -/
noncomputable def v01487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 41 ⟨5, 63, 0, 3, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01488. -/
noncomputable def v01488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 42 ⟨5, 63, 0, 3, #[0, 0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01489. -/
noncomputable def v01489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 43 ⟨5, 63, 0, 3, #[0, 0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01490. -/
noncomputable def v01490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 44 ⟨5, 63, 0, 3, #[0, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01491. -/
noncomputable def v01491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 45 ⟨5, 63, 0, 3, #[0, 1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01492. -/
noncomputable def v01492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 46 ⟨5, 63, 0, 3, #[0, 1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01493. -/
noncomputable def v01493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 47 ⟨5, 63, 0, 3, #[0, 2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01494. -/
noncomputable def v01494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 48 ⟨5, 63, 0, 3, #[1, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01495. -/
noncomputable def v01495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 49 ⟨5, 63, 0, 3, #[1, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01496. -/
noncomputable def v01496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 50 ⟨5, 63, 0, 3, #[1, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01497. -/
noncomputable def v01497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 51 ⟨5, 63, 0, 3, #[1, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01498. -/
noncomputable def v01498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 52 ⟨5, 63, 0, 3, #[2, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01499. -/
noncomputable def v01499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 53 ⟨5, 63, 0, 4, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01500. -/
noncomputable def v01500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 54 ⟨5, 63, 0, 4, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01501. -/
noncomputable def v01501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 55 ⟨5, 63, 0, 4, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01502. -/
noncomputable def v01502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 56 ⟨5, 63, 0, 4, #[0, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01503. -/
noncomputable def v01503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 57 ⟨5, 63, 0, 4, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01504. -/
noncomputable def v01504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 58 ⟨5, 63, 0, 4, #[0, 0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01505. -/
noncomputable def v01505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 59 ⟨5, 63, 0, 4, #[0, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01506. -/
noncomputable def v01506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 60 ⟨5, 63, 0, 4, #[0, 0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01507. -/
noncomputable def v01507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 61 ⟨5, 63, 0, 4, #[0, 0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01508. -/
noncomputable def v01508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 62 ⟨5, 63, 0, 4, #[0, 0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01509. -/
noncomputable def v01509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 63 ⟨5, 63, 0, 4, #[0, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01510. -/
noncomputable def v01510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 64 ⟨5, 63, 0, 4, #[0, 1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01511. -/
noncomputable def v01511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 65 ⟨5, 63, 0, 4, #[0, 1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01512. -/
noncomputable def v01512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 66 ⟨5, 63, 0, 4, #[0, 1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01513. -/
noncomputable def v01513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 67 ⟨5, 63, 0, 4, #[0, 2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01514. -/
noncomputable def v01514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 68 ⟨5, 63, 0, 4, #[1, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01515. -/
noncomputable def v01515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 69 ⟨5, 63, 0, 4, #[1, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01516. -/
noncomputable def v01516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 70 ⟨5, 63, 0, 4, #[1, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01517. -/
noncomputable def v01517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 71 ⟨5, 63, 0, 4, #[1, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01518. -/
noncomputable def v01518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 72 ⟨5, 63, 0, 4, #[1, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01519. -/
noncomputable def v01519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 73 ⟨5, 63, 0, 4, #[2, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01520. -/
noncomputable def v01520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 74 ⟨5, 63, 1, 1, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01521. -/
noncomputable def v01521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 75 ⟨5, 63, 1, 1, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01522. -/
noncomputable def v01522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 76 ⟨5, 63, 1, 1, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01523. -/
noncomputable def v01523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 77 ⟨5, 63, 1, 1, #[0, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01524. -/
noncomputable def v01524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 78 ⟨5, 63, 1, 1, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01525. -/
noncomputable def v01525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 79 ⟨5, 63, 1, 1, #[0, 0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01526. -/
noncomputable def v01526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 80 ⟨5, 63, 1, 1, #[0, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01527. -/
noncomputable def v01527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 81 ⟨5, 63, 1, 1, #[0, 0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01528. -/
noncomputable def v01528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 82 ⟨5, 63, 1, 1, #[0, 0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01529. -/
noncomputable def v01529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 83 ⟨5, 63, 1, 1, #[0, 0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01530. -/
noncomputable def v01530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 84 ⟨5, 63, 1, 1, #[0, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01531. -/
noncomputable def v01531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 85 ⟨5, 63, 1, 1, #[0, 1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01532. -/
noncomputable def v01532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 86 ⟨5, 63, 1, 1, #[0, 1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01533. -/
noncomputable def v01533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 87 ⟨5, 63, 1, 1, #[0, 1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01534. -/
noncomputable def v01534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 88 ⟨5, 63, 1, 1, #[0, 2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01535. -/
noncomputable def v01535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 89 ⟨5, 63, 1, 1, #[1, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01536. -/
noncomputable def v01536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 90 ⟨5, 63, 1, 1, #[1, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01537. -/
noncomputable def v01537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 91 ⟨5, 63, 1, 1, #[1, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01538. -/
noncomputable def v01538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 92 ⟨5, 63, 1, 1, #[1, 0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01539. -/
noncomputable def v01539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 93 ⟨5, 63, 1, 1, #[1, 1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01540. -/
noncomputable def v01540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 94 ⟨5, 63, 1, 1, #[2, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01541. -/
noncomputable def v01541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 95 ⟨5, 63, 1, 2, #[0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01542. -/
noncomputable def v01542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 96 ⟨5, 63, 1, 2, #[0, 0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01543. -/
noncomputable def v01543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 97 ⟨5, 63, 1, 2, #[0, 0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01544. -/
noncomputable def v01544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 98 ⟨5, 63, 1, 2, #[0, 0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01545. -/
noncomputable def v01545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 99 ⟨5, 63, 1, 2, #[0, 0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 01546. -/
noncomputable def v01546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 100 ⟨5, 63, 1, 2, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01547. -/
noncomputable def v01547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 101 ⟨5, 63, 1, 2, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01548. -/
noncomputable def v01548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 102 ⟨5, 63, 1, 2, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01549. -/
noncomputable def v01549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 103 ⟨5, 63, 1, 2, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01550. -/
noncomputable def v01550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 104 ⟨5, 63, 1, 2, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01551. -/
noncomputable def v01551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 105 ⟨5, 63, 1, 2, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01552. -/
noncomputable def v01552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 106 ⟨5, 63, 1, 2, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01553. -/
noncomputable def v01553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 107 ⟨5, 63, 1, 2, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01554. -/
noncomputable def v01554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 108 ⟨5, 63, 1, 2, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01555. -/
noncomputable def v01555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 109 ⟨5, 63, 1, 2, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01556. -/
noncomputable def v01556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 110 ⟨5, 63, 1, 2, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01557. -/
noncomputable def v01557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 111 ⟨5, 63, 1, 3, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01558. -/
noncomputable def v01558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 112 ⟨5, 63, 1, 3, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01559. -/
noncomputable def v01559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 113 ⟨5, 63, 1, 3, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01560. -/
noncomputable def v01560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 114 ⟨5, 63, 1, 3, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01561. -/
noncomputable def v01561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 115 ⟨5, 63, 1, 3, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01562. -/
noncomputable def v01562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 116 ⟨5, 63, 1, 3, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01563. -/
noncomputable def v01563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 117 ⟨5, 63, 1, 3, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01564. -/
noncomputable def v01564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 118 ⟨5, 63, 1, 3, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01565. -/
noncomputable def v01565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 119 ⟨5, 63, 1, 3, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01566. -/
noncomputable def v01566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 120 ⟨5, 63, 1, 3, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01567. -/
noncomputable def v01567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 121 ⟨5, 63, 1, 3, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01568. -/
noncomputable def v01568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 122 ⟨5, 63, 1, 3, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01569. -/
noncomputable def v01569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 123 ⟨5, 63, 1, 3, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01570. -/
noncomputable def v01570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 124 ⟨5, 63, 1, 3, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01571. -/
noncomputable def v01571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 125 ⟨5, 63, 1, 3, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01572. -/
noncomputable def v01572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 126 ⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01573. -/
noncomputable def v01573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 127 ⟨5, 63, 1, 3, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01574. -/
noncomputable def v01574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 128 ⟨5, 63, 1, 3, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01575. -/
noncomputable def v01575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 129 ⟨5, 63, 1, 3, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01576. -/
noncomputable def v01576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 130 ⟨5, 63, 1, 3, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01577. -/
noncomputable def v01577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 131 ⟨5, 63, 1, 3, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01578. -/
noncomputable def v01578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 132 ⟨5, 63, 1, 4, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01579. -/
noncomputable def v01579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 133 ⟨5, 63, 1, 4, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01580. -/
noncomputable def v01580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 134 ⟨5, 63, 1, 4, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01581. -/
noncomputable def v01581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 135 ⟨5, 63, 1, 4, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01582. -/
noncomputable def v01582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 136 ⟨5, 63, 1, 4, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01583. -/
noncomputable def v01583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 137 ⟨5, 63, 1, 4, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01584. -/
noncomputable def v01584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 138 ⟨5, 63, 1, 4, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01585. -/
noncomputable def v01585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 139 ⟨5, 63, 1, 4, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01586. -/
noncomputable def v01586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 140 ⟨5, 63, 1, 4, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01587. -/
noncomputable def v01587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 141 ⟨5, 63, 1, 4, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01588. -/
noncomputable def v01588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 142 ⟨5, 63, 1, 4, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01589. -/
noncomputable def v01589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 143 ⟨5, 63, 1, 4, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01590. -/
noncomputable def v01590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 144 ⟨5, 63, 1, 4, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01591. -/
noncomputable def v01591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 145 ⟨5, 63, 1, 4, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01592. -/
noncomputable def v01592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 146 ⟨5, 63, 1, 4, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01593. -/
noncomputable def v01593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 147 ⟨5, 63, 1, 4, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01594. -/
noncomputable def v01594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 148 ⟨5, 63, 1, 4, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01595. -/
noncomputable def v01595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 149 ⟨5, 63, 1, 4, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01596. -/
noncomputable def v01596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 150 ⟨5, 63, 1, 4, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01597. -/
noncomputable def v01597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 151 ⟨5, 63, 1, 4, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01598. -/
noncomputable def v01598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 152 ⟨5, 63, 1, 4, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01599. -/
noncomputable def v01599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 153 ⟨5, 63, 1, 5, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01600. -/
noncomputable def v01600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 154 ⟨5, 63, 1, 5, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01601. -/
noncomputable def v01601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 155 ⟨5, 63, 1, 5, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01602. -/
noncomputable def v01602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 156 ⟨5, 63, 1, 5, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01603. -/
noncomputable def v01603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 157 ⟨5, 63, 1, 5, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01604. -/
noncomputable def v01604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 158 ⟨5, 63, 1, 5, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01605. -/
noncomputable def v01605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 159 ⟨5, 63, 1, 5, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01606. -/
noncomputable def v01606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 160 ⟨5, 63, 1, 5, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01607. -/
noncomputable def v01607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 161 ⟨5, 63, 1, 5, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01608. -/
noncomputable def v01608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 162 ⟨5, 63, 1, 5, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01609. -/
noncomputable def v01609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 163 ⟨5, 63, 1, 5, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01610. -/
noncomputable def v01610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 164 ⟨5, 63, 1, 5, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01611. -/
noncomputable def v01611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 165 ⟨5, 63, 1, 5, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01612. -/
noncomputable def v01612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 166 ⟨5, 63, 1, 5, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01613. -/
noncomputable def v01613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 167 ⟨5, 63, 1, 5, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01614. -/
noncomputable def v01614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 168 ⟨5, 63, 1, 5, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01615. -/
noncomputable def v01615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 169 ⟨5, 63, 1, 5, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01616. -/
noncomputable def v01616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 170 ⟨5, 63, 1, 5, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01617. -/
noncomputable def v01617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 171 ⟨5, 63, 1, 5, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01618. -/
noncomputable def v01618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 172 ⟨5, 63, 1, 5, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01619. -/
noncomputable def v01619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 173 ⟨5, 63, 1, 5, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01620. -/
noncomputable def v01620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 174 ⟨5, 63, 3, 3, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01621. -/
noncomputable def v01621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 175 ⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01622. -/
noncomputable def v01622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 176 ⟨5, 63, 3, 3, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01623. -/
noncomputable def v01623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 177 ⟨5, 63, 3, 3, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01624. -/
noncomputable def v01624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 178 ⟨5, 63, 3, 3, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01625. -/
noncomputable def v01625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 179 ⟨5, 63, 3, 3, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01626. -/
noncomputable def v01626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 180 ⟨5, 63, 3, 3, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01627. -/
noncomputable def v01627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 181 ⟨5, 63, 3, 3, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01628. -/
noncomputable def v01628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 182 ⟨5, 63, 3, 3, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01629. -/
noncomputable def v01629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 183 ⟨5, 63, 3, 3, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01630. -/
noncomputable def v01630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 184 ⟨5, 63, 3, 3, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01631. -/
noncomputable def v01631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 185 ⟨5, 63, 3, 3, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01632. -/
noncomputable def v01632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 186 ⟨5, 63, 3, 3, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01633. -/
noncomputable def v01633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 187 ⟨5, 63, 3, 3, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01634. -/
noncomputable def v01634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 188 ⟨5, 63, 3, 3, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01635. -/
noncomputable def v01635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 189 ⟨5, 63, 3, 3, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01636. -/
noncomputable def v01636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 190 ⟨5, 63, 3, 4, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01637. -/
noncomputable def v01637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 191 ⟨5, 63, 3, 4, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01638. -/
noncomputable def v01638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 192 ⟨5, 63, 3, 4, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01639. -/
noncomputable def v01639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 193 ⟨5, 63, 3, 4, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01640. -/
noncomputable def v01640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 194 ⟨5, 63, 3, 4, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01641. -/
noncomputable def v01641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 195 ⟨5, 63, 3, 4, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01642. -/
noncomputable def v01642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 196 ⟨5, 63, 3, 4, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01643. -/
noncomputable def v01643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 197 ⟨5, 63, 3, 4, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01644. -/
noncomputable def v01644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 198 ⟨5, 63, 3, 4, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01645. -/
noncomputable def v01645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 199 ⟨5, 63, 3, 4, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01646. -/
noncomputable def v01646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 200 ⟨5, 63, 3, 4, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01647. -/
noncomputable def v01647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 201 ⟨5, 63, 3, 4, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01648. -/
noncomputable def v01648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 202 ⟨5, 63, 3, 4, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01649. -/
noncomputable def v01649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 203 ⟨5, 63, 3, 4, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01650. -/
noncomputable def v01650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 204 ⟨5, 63, 3, 4, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01651. -/
noncomputable def v01651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 205 ⟨5, 63, 3, 4, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01652. -/
noncomputable def v01652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 206 ⟨5, 63, 3, 4, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01653. -/
noncomputable def v01653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 207 ⟨5, 63, 3, 4, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01654. -/
noncomputable def v01654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 208 ⟨5, 63, 3, 4, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01655. -/
noncomputable def v01655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 209 ⟨5, 63, 3, 4, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01656. -/
noncomputable def v01656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 210 ⟨5, 63, 3, 4, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01657. -/
noncomputable def v01657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 211 ⟨5, 63, 4, 4, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01658. -/
noncomputable def v01658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 212 ⟨5, 63, 4, 4, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01659. -/
noncomputable def v01659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 213 ⟨5, 63, 4, 4, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01660. -/
noncomputable def v01660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 214 ⟨5, 63, 4, 4, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01661. -/
noncomputable def v01661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 215 ⟨5, 63, 4, 4, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01662. -/
noncomputable def v01662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 216 ⟨5, 63, 4, 4, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01663. -/
noncomputable def v01663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 217 ⟨5, 63, 4, 4, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01664. -/
noncomputable def v01664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 218 ⟨5, 63, 4, 4, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01665. -/
noncomputable def v01665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 219 ⟨5, 63, 4, 4, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01666. -/
noncomputable def v01666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 220 ⟨5, 63, 4, 4, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01667. -/
noncomputable def v01667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 221 ⟨5, 63, 4, 4, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01668. -/
noncomputable def v01668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 222 ⟨5, 63, 4, 4, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01669. -/
noncomputable def v01669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 223 ⟨5, 63, 4, 4, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01670. -/
noncomputable def v01670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 224 ⟨5, 63, 4, 4, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01671. -/
noncomputable def v01671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 225 ⟨5, 63, 4, 4, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01672. -/
noncomputable def v01672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 226 ⟨5, 63, 4, 4, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01673. -/
noncomputable def v01673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 227 ⟨5, 63, 4, 4, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01674. -/
noncomputable def v01674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 228 ⟨5, 63, 4, 4, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01675. -/
noncomputable def v01675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 229 ⟨5, 63, 4, 4, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01676. -/
noncomputable def v01676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 230 ⟨5, 63, 4, 4, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01677. -/
noncomputable def v01677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 231 ⟨5, 63, 4, 4, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01678. -/
noncomputable def v01678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 232 ⟨5, 63, 4, 5, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01679. -/
noncomputable def v01679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 233 ⟨5, 63, 4, 5, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01680. -/
noncomputable def v01680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 234 ⟨5, 63, 4, 5, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01681. -/
noncomputable def v01681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 235 ⟨5, 63, 4, 5, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01682. -/
noncomputable def v01682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 236 ⟨5, 63, 4, 5, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01683. -/
noncomputable def v01683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 237 ⟨5, 63, 4, 5, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01684. -/
noncomputable def v01684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 238 ⟨5, 63, 4, 5, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01685. -/
noncomputable def v01685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 239 ⟨5, 63, 4, 5, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01686. -/
noncomputable def v01686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 240 ⟨5, 63, 4, 5, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01687. -/
noncomputable def v01687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 241 ⟨5, 63, 4, 5, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01688. -/
noncomputable def v01688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 242 ⟨5, 63, 4, 5, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01689. -/
noncomputable def v01689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 243 ⟨5, 63, 4, 5, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01690. -/
noncomputable def v01690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 244 ⟨5, 63, 4, 5, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01691. -/
noncomputable def v01691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 245 ⟨5, 63, 4, 5, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01692. -/
noncomputable def v01692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 246 ⟨5, 63, 4, 5, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01693. -/
noncomputable def v01693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys63
    EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid 247 ⟨5, 63, 4, 5, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01694. -/
noncomputable def v01694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 0 ⟨5, 126, 1, 1, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01695. -/
noncomputable def v01695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 1 ⟨5, 126, 1, 1, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01696. -/
noncomputable def v01696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 2 ⟨5, 126, 1, 1, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01697. -/
noncomputable def v01697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 3 ⟨5, 126, 1, 1, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01698. -/
noncomputable def v01698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 4 ⟨5, 126, 1, 1, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01699. -/
noncomputable def v01699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 5 ⟨5, 126, 1, 1, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01700. -/
noncomputable def v01700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 6 ⟨5, 126, 1, 1, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01701. -/
noncomputable def v01701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 7 ⟨5, 126, 1, 1, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01702. -/
noncomputable def v01702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 8 ⟨5, 126, 1, 1, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01703. -/
noncomputable def v01703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 9 ⟨5, 126, 1, 1, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01704. -/
noncomputable def v01704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 10 ⟨5, 126, 1, 1, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01705. -/
noncomputable def v01705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 11 ⟨5, 126, 1, 1, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01706. -/
noncomputable def v01706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 12 ⟨5, 126, 1, 1, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01707. -/
noncomputable def v01707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 13 ⟨5, 126, 1, 1, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01708. -/
noncomputable def v01708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 14 ⟨5, 126, 1, 1, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01709. -/
noncomputable def v01709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 15 ⟨5, 126, 1, 1, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01710. -/
noncomputable def v01710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 16 ⟨5, 126, 1, 2, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01711. -/
noncomputable def v01711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 17 ⟨5, 126, 1, 2, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01712. -/
noncomputable def v01712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 18 ⟨5, 126, 1, 2, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01713. -/
noncomputable def v01713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 19 ⟨5, 126, 1, 2, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01714. -/
noncomputable def v01714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 20 ⟨5, 126, 1, 2, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01715. -/
noncomputable def v01715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 21 ⟨5, 126, 1, 2, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01716. -/
noncomputable def v01716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 22 ⟨5, 126, 1, 2, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01717. -/
noncomputable def v01717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 23 ⟨5, 126, 1, 2, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01718. -/
noncomputable def v01718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 24 ⟨5, 126, 1, 2, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01719. -/
noncomputable def v01719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 25 ⟨5, 126, 1, 2, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01720. -/
noncomputable def v01720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 26 ⟨5, 126, 1, 2, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01721. -/
noncomputable def v01721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 27 ⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01722. -/
noncomputable def v01722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 28 ⟨5, 126, 1, 2, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01723. -/
noncomputable def v01723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 29 ⟨5, 126, 1, 2, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01724. -/
noncomputable def v01724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 30 ⟨5, 126, 1, 2, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01725. -/
noncomputable def v01725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 31 ⟨5, 126, 1, 2, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01726. -/
noncomputable def v01726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 32 ⟨5, 126, 1, 4, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01727. -/
noncomputable def v01727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 33 ⟨5, 126, 1, 4, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01728. -/
noncomputable def v01728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 34 ⟨5, 126, 1, 4, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01729. -/
noncomputable def v01729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 35 ⟨5, 126, 1, 4, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01730. -/
noncomputable def v01730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 36 ⟨5, 126, 1, 4, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01731. -/
noncomputable def v01731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 37 ⟨5, 126, 1, 4, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01732. -/
noncomputable def v01732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 38 ⟨5, 126, 1, 4, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01733. -/
noncomputable def v01733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 39 ⟨5, 126, 1, 4, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01734. -/
noncomputable def v01734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 40 ⟨5, 126, 1, 4, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01735. -/
noncomputable def v01735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 41 ⟨5, 126, 1, 4, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01736. -/
noncomputable def v01736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 42 ⟨5, 126, 1, 4, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01737. -/
noncomputable def v01737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 43 ⟨5, 126, 1, 4, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01738. -/
noncomputable def v01738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 44 ⟨5, 126, 1, 5, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01739. -/
noncomputable def v01739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 45 ⟨5, 126, 1, 5, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01740. -/
noncomputable def v01740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 46 ⟨5, 126, 1, 5, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01741. -/
noncomputable def v01741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 47 ⟨5, 126, 1, 5, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01742. -/
noncomputable def v01742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 48 ⟨5, 126, 1, 5, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01743. -/
noncomputable def v01743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 49 ⟨5, 126, 1, 5, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01744. -/
noncomputable def v01744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 50 ⟨5, 126, 1, 5, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01745. -/
noncomputable def v01745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 51 ⟨5, 126, 1, 5, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01746. -/
noncomputable def v01746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 52 ⟨5, 126, 1, 5, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01747. -/
noncomputable def v01747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 53 ⟨5, 126, 1, 5, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01748. -/
noncomputable def v01748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 54 ⟨5, 126, 1, 5, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01749. -/
noncomputable def v01749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 55 ⟨5, 126, 1, 5, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01750. -/
noncomputable def v01750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys126
    EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid 56 ⟨5, 126, 1, 5, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01751. -/
noncomputable def v01751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 0 ⟨5, 127, 0, 0, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01752. -/
noncomputable def v01752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 1 ⟨5, 127, 0, 0, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01753. -/
noncomputable def v01753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 2 ⟨5, 127, 0, 0, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01754. -/
noncomputable def v01754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 3 ⟨5, 127, 0, 0, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01755. -/
noncomputable def v01755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 4 ⟨5, 127, 0, 0, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01756. -/
noncomputable def v01756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 5 ⟨5, 127, 0, 0, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01757. -/
noncomputable def v01757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 6 ⟨5, 127, 0, 0, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01758. -/
noncomputable def v01758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 7 ⟨5, 127, 0, 0, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01759. -/
noncomputable def v01759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 8 ⟨5, 127, 0, 1, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01760. -/
noncomputable def v01760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 9 ⟨5, 127, 0, 1, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01761. -/
noncomputable def v01761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 10 ⟨5, 127, 0, 1, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01762. -/
noncomputable def v01762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 11 ⟨5, 127, 0, 1, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01763. -/
noncomputable def v01763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 12 ⟨5, 127, 0, 1, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01764. -/
noncomputable def v01764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 13 ⟨5, 127, 0, 1, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01765. -/
noncomputable def v01765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 14 ⟨5, 127, 0, 1, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01766. -/
noncomputable def v01766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 15 ⟨5, 127, 0, 1, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01767. -/
noncomputable def v01767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 16 ⟨5, 127, 0, 1, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01768. -/
noncomputable def v01768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 17 ⟨5, 127, 0, 1, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01769. -/
noncomputable def v01769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 18 ⟨5, 127, 0, 1, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01770. -/
noncomputable def v01770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 19 ⟨5, 127, 0, 1, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01771. -/
noncomputable def v01771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 20 ⟨5, 127, 0, 1, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01772. -/
noncomputable def v01772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 21 ⟨5, 127, 0, 1, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01773. -/
noncomputable def v01773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 22 ⟨5, 127, 0, 1, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01774. -/
noncomputable def v01774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 23 ⟨5, 127, 0, 1, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01775. -/
noncomputable def v01775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 24 ⟨5, 127, 1, 1, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01776. -/
noncomputable def v01776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 25 ⟨5, 127, 1, 1, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01777. -/
noncomputable def v01777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 26 ⟨5, 127, 1, 1, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01778. -/
noncomputable def v01778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 27 ⟨5, 127, 1, 1, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01779. -/
noncomputable def v01779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 28 ⟨5, 127, 1, 1, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01780. -/
noncomputable def v01780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 29 ⟨5, 127, 1, 1, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01781. -/
noncomputable def v01781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 30 ⟨5, 127, 1, 1, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01782. -/
noncomputable def v01782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 31 ⟨5, 127, 1, 1, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01783. -/
noncomputable def v01783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 32 ⟨5, 127, 1, 1, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01784. -/
noncomputable def v01784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 33 ⟨5, 127, 1, 1, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01785. -/
noncomputable def v01785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 34 ⟨5, 127, 1, 1, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01786. -/
noncomputable def v01786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 35 ⟨5, 127, 1, 1, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01787. -/
noncomputable def v01787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 36 ⟨5, 127, 1, 1, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01788. -/
noncomputable def v01788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 37 ⟨5, 127, 1, 1, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01789. -/
noncomputable def v01789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 38 ⟨5, 127, 1, 1, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01790. -/
noncomputable def v01790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 39 ⟨5, 127, 1, 1, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01791. -/
noncomputable def v01791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 40 ⟨5, 127, 1, 2, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01792. -/
noncomputable def v01792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 41 ⟨5, 127, 1, 2, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01793. -/
noncomputable def v01793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 42 ⟨5, 127, 1, 2, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01794. -/
noncomputable def v01794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 43 ⟨5, 127, 1, 2, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01795. -/
noncomputable def v01795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 44 ⟨5, 127, 1, 2, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01796. -/
noncomputable def v01796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 45 ⟨5, 127, 1, 2, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01797. -/
noncomputable def v01797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 46 ⟨5, 127, 1, 2, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01798. -/
noncomputable def v01798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 47 ⟨5, 127, 1, 2, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01799. -/
noncomputable def v01799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 48 ⟨5, 127, 1, 2, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01800. -/
noncomputable def v01800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 49 ⟨5, 127, 1, 2, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01801. -/
noncomputable def v01801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 50 ⟨5, 127, 1, 2, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01802. -/
noncomputable def v01802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 51 ⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01803. -/
noncomputable def v01803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 52 ⟨5, 127, 1, 2, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01804. -/
noncomputable def v01804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 53 ⟨5, 127, 1, 2, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01805. -/
noncomputable def v01805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 54 ⟨5, 127, 1, 2, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01806. -/
noncomputable def v01806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 55 ⟨5, 127, 1, 2, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01807. -/
noncomputable def v01807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 56 ⟨5, 127, 1, 4, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01808. -/
noncomputable def v01808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 57 ⟨5, 127, 1, 4, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01809. -/
noncomputable def v01809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 58 ⟨5, 127, 1, 4, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01810. -/
noncomputable def v01810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 59 ⟨5, 127, 1, 4, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01811. -/
noncomputable def v01811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 60 ⟨5, 127, 1, 4, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01812. -/
noncomputable def v01812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 61 ⟨5, 127, 1, 4, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01813. -/
noncomputable def v01813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 62 ⟨5, 127, 1, 4, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01814. -/
noncomputable def v01814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 63 ⟨5, 127, 1, 4, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01815. -/
noncomputable def v01815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 64 ⟨5, 127, 1, 4, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01816. -/
noncomputable def v01816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 65 ⟨5, 127, 1, 4, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01817. -/
noncomputable def v01817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 66 ⟨5, 127, 1, 4, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01818. -/
noncomputable def v01818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 67 ⟨5, 127, 1, 4, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01819. -/
noncomputable def v01819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 68 ⟨5, 127, 1, 5, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01820. -/
noncomputable def v01820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 69 ⟨5, 127, 1, 5, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01821. -/
noncomputable def v01821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 70 ⟨5, 127, 1, 5, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01822. -/
noncomputable def v01822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 71 ⟨5, 127, 1, 5, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01823. -/
noncomputable def v01823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 72 ⟨5, 127, 1, 5, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01824. -/
noncomputable def v01824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 73 ⟨5, 127, 1, 5, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01825. -/
noncomputable def v01825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 74 ⟨5, 127, 1, 5, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01826. -/
noncomputable def v01826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 75 ⟨5, 127, 1, 5, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01827. -/
noncomputable def v01827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 76 ⟨5, 127, 1, 5, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01828. -/
noncomputable def v01828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 77 ⟨5, 127, 1, 5, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01829. -/
noncomputable def v01829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 78 ⟨5, 127, 1, 5, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01830. -/
noncomputable def v01830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 79 ⟨5, 127, 1, 5, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 01831. -/
noncomputable def v01831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys127
    EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid 80 ⟨5, 127, 1, 5, #[1, 1, 0, 0, 0]⟩
    rfl
end EN.Certificate.SharedKeys
