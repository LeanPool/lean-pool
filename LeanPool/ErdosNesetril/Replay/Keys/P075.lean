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
/-- The canonical keys on 7 active vertices and adjacency mask 384501. -/
noncomputable def group7Mask384501 : List PatternKey := [⟨7, 384501, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 384501, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384501, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384501, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384501, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384501, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384501, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384501, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384501, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384501, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384501, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384501, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384501, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384501, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384501, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384501, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384501, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384501, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384501, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384501, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384501, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384501, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384501, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384501, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384501, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384501, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384501, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384501, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384501, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_384501_valid : ∀ k ∈ group7Mask384501, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (384501 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 46199. -/
noncomputable def v46199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 0 ⟨7, 384501, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46200. -/
noncomputable def v46200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 1 ⟨7, 384501, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46201. -/
noncomputable def v46201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 2 ⟨7, 384501, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46202. -/
noncomputable def v46202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 3 ⟨7, 384501, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46203. -/
noncomputable def v46203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 4 ⟨7, 384501, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46204. -/
noncomputable def v46204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 5 ⟨7, 384501, 0, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46205. -/
noncomputable def v46205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 6 ⟨7, 384501, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46206. -/
noncomputable def v46206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 7 ⟨7, 384501, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46207. -/
noncomputable def v46207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 8 ⟨7, 384501, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46208. -/
noncomputable def v46208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 9 ⟨7, 384501, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46209. -/
noncomputable def v46209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 10 ⟨7, 384501, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46210. -/
noncomputable def v46210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 11 ⟨7, 384501, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46211. -/
noncomputable def v46211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 12 ⟨7, 384501, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46212. -/
noncomputable def v46212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 13 ⟨7, 384501, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46213. -/
noncomputable def v46213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 14 ⟨7, 384501, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46214. -/
noncomputable def v46214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 15 ⟨7, 384501, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46215. -/
noncomputable def v46215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 16 ⟨7, 384501, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46216. -/
noncomputable def v46216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 17 ⟨7, 384501, 4, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46217. -/
noncomputable def v46217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 18 ⟨7, 384501, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46218. -/
noncomputable def v46218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 19 ⟨7, 384501, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46219. -/
noncomputable def v46219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 20 ⟨7, 384501, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46220. -/
noncomputable def v46220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 21 ⟨7, 384501, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46221. -/
noncomputable def v46221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 22 ⟨7, 384501, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46222. -/
noncomputable def v46222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 23 ⟨7, 384501, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46223. -/
noncomputable def v46223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 24 ⟨7, 384501, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46224. -/
noncomputable def v46224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 25 ⟨7, 384501, 4, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46225. -/
noncomputable def v46225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 26 ⟨7, 384501, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46226. -/
noncomputable def v46226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 27 ⟨7, 384501, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46227. -/
noncomputable def v46227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 28 ⟨7, 384501, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46228. -/
noncomputable def v46228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 29 ⟨7, 384501, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46229. -/
noncomputable def v46229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 30 ⟨7, 384501, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46230. -/
noncomputable def v46230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 31 ⟨7, 384501, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46231. -/
noncomputable def v46231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 32 ⟨7, 384501, 6, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46232. -/
noncomputable def v46232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 33 ⟨7, 384501, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46233. -/
noncomputable def v46233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 34 ⟨7, 384501, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46234. -/
noncomputable def v46234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 35 ⟨7, 384501, 6, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46235. -/
noncomputable def v46235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 36 ⟨7, 384501, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46236. -/
noncomputable def v46236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 37 ⟨7, 384501, 7, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46237. -/
noncomputable def v46237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 38 ⟨7, 384501, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46238. -/
noncomputable def v46238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 39 ⟨7, 384501, 7, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46239. -/
noncomputable def v46239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 40 ⟨7, 384501, 7, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46240. -/
noncomputable def v46240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 41 ⟨7, 384501, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46241. -/
noncomputable def v46241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 42 ⟨7, 384501, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46242. -/
noncomputable def v46242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 43 ⟨7, 384501, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46243. -/
noncomputable def v46243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 44 ⟨7, 384501, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46244. -/
noncomputable def v46244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 45 ⟨7, 384501, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46245. -/
noncomputable def v46245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 46 ⟨7, 384501, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46246. -/
noncomputable def v46246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 47 ⟨7, 384501, 8, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46247. -/
noncomputable def v46247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 48 ⟨7, 384501, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46248. -/
noncomputable def v46248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 49 ⟨7, 384501, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46249. -/
noncomputable def v46249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 50 ⟨7, 384501, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46250. -/
noncomputable def v46250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 51 ⟨7, 384501, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46251. -/
noncomputable def v46251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 52 ⟨7, 384501, 10, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46252. -/
noncomputable def v46252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 53 ⟨7, 384501, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46253. -/
noncomputable def v46253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 54 ⟨7, 384501, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46254. -/
noncomputable def v46254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 55 ⟨7, 384501, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46255. -/
noncomputable def v46255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384501 group7_384501_valid 56 ⟨7, 384501, 14, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 384503. -/
noncomputable def group7Mask384503 : List PatternKey := [⟨7, 384503, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 384503, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384503, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_384503_valid : ∀ k ∈ group7Mask384503, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (384503 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 46256. -/
noncomputable def v46256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 0 ⟨7, 384503, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46257. -/
noncomputable def v46257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 1 ⟨7, 384503, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46258. -/
noncomputable def v46258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 2 ⟨7, 384503, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46259. -/
noncomputable def v46259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 3 ⟨7, 384503, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46260. -/
noncomputable def v46260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 4 ⟨7, 384503, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46261. -/
noncomputable def v46261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 5 ⟨7, 384503, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46262. -/
noncomputable def v46262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 6 ⟨7, 384503, 0, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46263. -/
noncomputable def v46263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 7 ⟨7, 384503, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46264. -/
noncomputable def v46264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 8 ⟨7, 384503, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46265. -/
noncomputable def v46265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 9 ⟨7, 384503, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46266. -/
noncomputable def v46266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 10 ⟨7, 384503, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46267. -/
noncomputable def v46267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 11 ⟨7, 384503, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46268. -/
noncomputable def v46268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 12 ⟨7, 384503, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46269. -/
noncomputable def v46269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 13 ⟨7, 384503, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46270. -/
noncomputable def v46270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 14 ⟨7, 384503, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46271. -/
noncomputable def v46271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 15 ⟨7, 384503, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46272. -/
noncomputable def v46272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 16 ⟨7, 384503, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46273. -/
noncomputable def v46273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 17 ⟨7, 384503, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46274. -/
noncomputable def v46274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 18 ⟨7, 384503, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46275. -/
noncomputable def v46275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 19 ⟨7, 384503, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46276. -/
noncomputable def v46276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 20 ⟨7, 384503, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46277. -/
noncomputable def v46277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 21 ⟨7, 384503, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46278. -/
noncomputable def v46278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 22 ⟨7, 384503, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46279. -/
noncomputable def v46279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 23 ⟨7, 384503, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46280. -/
noncomputable def v46280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 24 ⟨7, 384503, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46281. -/
noncomputable def v46281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 25 ⟨7, 384503, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46282. -/
noncomputable def v46282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 26 ⟨7, 384503, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46283. -/
noncomputable def v46283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 27 ⟨7, 384503, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46284. -/
noncomputable def v46284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 28 ⟨7, 384503, 4, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46285. -/
noncomputable def v46285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 29 ⟨7, 384503, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46286. -/
noncomputable def v46286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 30 ⟨7, 384503, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46287. -/
noncomputable def v46287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 31 ⟨7, 384503, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46288. -/
noncomputable def v46288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 32 ⟨7, 384503, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46289. -/
noncomputable def v46289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 33 ⟨7, 384503, 4, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46290. -/
noncomputable def v46290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 34 ⟨7, 384503, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46291. -/
noncomputable def v46291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 35 ⟨7, 384503, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46292. -/
noncomputable def v46292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 36 ⟨7, 384503, 5, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46293. -/
noncomputable def v46293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 37 ⟨7, 384503, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46294. -/
noncomputable def v46294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 38 ⟨7, 384503, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46295. -/
noncomputable def v46295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 39 ⟨7, 384503, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46296. -/
noncomputable def v46296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 40 ⟨7, 384503, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46297. -/
noncomputable def v46297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 41 ⟨7, 384503, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46298. -/
noncomputable def v46298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 42 ⟨7, 384503, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46299. -/
noncomputable def v46299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 43 ⟨7, 384503, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46300. -/
noncomputable def v46300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 44 ⟨7, 384503, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46301. -/
noncomputable def v46301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 45 ⟨7, 384503, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46302. -/
noncomputable def v46302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 46 ⟨7, 384503, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46303. -/
noncomputable def v46303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 47 ⟨7, 384503, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46304. -/
noncomputable def v46304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 48 ⟨7, 384503, 6, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46305. -/
noncomputable def v46305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 49 ⟨7, 384503, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46306. -/
noncomputable def v46306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 50 ⟨7, 384503, 7, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46307. -/
noncomputable def v46307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 51 ⟨7, 384503, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46308. -/
noncomputable def v46308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 52 ⟨7, 384503, 7, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46309. -/
noncomputable def v46309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 53 ⟨7, 384503, 7, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46310. -/
noncomputable def v46310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 54 ⟨7, 384503, 7, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46311. -/
noncomputable def v46311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 55 ⟨7, 384503, 7, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46312. -/
noncomputable def v46312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 56 ⟨7, 384503, 7, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46313. -/
noncomputable def v46313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 57 ⟨7, 384503, 7, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46314. -/
noncomputable def v46314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 58 ⟨7, 384503, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46315. -/
noncomputable def v46315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 59 ⟨7, 384503, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46316. -/
noncomputable def v46316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 60 ⟨7, 384503, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46317. -/
noncomputable def v46317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 61 ⟨7, 384503, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46318. -/
noncomputable def v46318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 62 ⟨7, 384503, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46319. -/
noncomputable def v46319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 63 ⟨7, 384503, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46320. -/
noncomputable def v46320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 64 ⟨7, 384503, 8, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46321. -/
noncomputable def v46321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 65 ⟨7, 384503, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46322. -/
noncomputable def v46322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 66 ⟨7, 384503, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46323. -/
noncomputable def v46323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 67 ⟨7, 384503, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46324. -/
noncomputable def v46324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 68 ⟨7, 384503, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46325. -/
noncomputable def v46325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 69 ⟨7, 384503, 10, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46326. -/
noncomputable def v46326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 70 ⟨7, 384503, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46327. -/
noncomputable def v46327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 71 ⟨7, 384503, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46328. -/
noncomputable def v46328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 72 ⟨7, 384503, 15, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46329. -/
noncomputable def v46329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 73 ⟨7, 384503, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46330. -/
noncomputable def v46330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 74 ⟨7, 384503, 16, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46331. -/
noncomputable def v46331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384503 group7_384503_valid 75 ⟨7, 384503, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 384511. -/
noncomputable def group7Mask384511 : List PatternKey := [⟨7, 384511, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 384511, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384511, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384511, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384511, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384511, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384511, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384511, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384511, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384511, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384511, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384511, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384511, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384511, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384511, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384511, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384511, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384511, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384511, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384511, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384511, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384511, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384511, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384511, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384511, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384511, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384511, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384511, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384511, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384511, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384511, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384511, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_384511_valid : ∀ k ∈ group7Mask384511, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (384511 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 46332. -/
noncomputable def v46332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 0 ⟨7, 384511, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46333. -/
noncomputable def v46333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 1 ⟨7, 384511, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46334. -/
noncomputable def v46334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 2 ⟨7, 384511, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46335. -/
noncomputable def v46335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 3 ⟨7, 384511, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46336. -/
noncomputable def v46336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 4 ⟨7, 384511, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46337. -/
noncomputable def v46337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 5 ⟨7, 384511, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46338. -/
noncomputable def v46338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 6 ⟨7, 384511, 0, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46339. -/
noncomputable def v46339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 7 ⟨7, 384511, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46340. -/
noncomputable def v46340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 8 ⟨7, 384511, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46341. -/
noncomputable def v46341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 9 ⟨7, 384511, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46342. -/
noncomputable def v46342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 10 ⟨7, 384511, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46343. -/
noncomputable def v46343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 11 ⟨7, 384511, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46344. -/
noncomputable def v46344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 12 ⟨7, 384511, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46345. -/
noncomputable def v46345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 13 ⟨7, 384511, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46346. -/
noncomputable def v46346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 14 ⟨7, 384511, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46347. -/
noncomputable def v46347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 15 ⟨7, 384511, 4, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46348. -/
noncomputable def v46348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 16 ⟨7, 384511, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46349. -/
noncomputable def v46349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 17 ⟨7, 384511, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46350. -/
noncomputable def v46350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 18 ⟨7, 384511, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46351. -/
noncomputable def v46351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 19 ⟨7, 384511, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46352. -/
noncomputable def v46352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 20 ⟨7, 384511, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46353. -/
noncomputable def v46353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 21 ⟨7, 384511, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46354. -/
noncomputable def v46354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 22 ⟨7, 384511, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46355. -/
noncomputable def v46355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 23 ⟨7, 384511, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46356. -/
noncomputable def v46356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 24 ⟨7, 384511, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46357. -/
noncomputable def v46357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 25 ⟨7, 384511, 7, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46358. -/
noncomputable def v46358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 26 ⟨7, 384511, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46359. -/
noncomputable def v46359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 27 ⟨7, 384511, 7, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46360. -/
noncomputable def v46360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 28 ⟨7, 384511, 7, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46361. -/
noncomputable def v46361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 29 ⟨7, 384511, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46362. -/
noncomputable def v46362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 30 ⟨7, 384511, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46363. -/
noncomputable def v46363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384511 group7_384511_valid 31 ⟨7, 384511, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 384697. -/
noncomputable def group7Mask384697 : List PatternKey := [⟨7, 384697, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 384697, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384697, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384697, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384697, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384697, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384697, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384697, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384697, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384697, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384697, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384697, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384697, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384697, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384697, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384697, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384697, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384697, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384697, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384697, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384697, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384697, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384697, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384697, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384697, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384697, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384697, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384697, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384697, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384697, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_384697_valid : ∀ k ∈ group7Mask384697, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (384697 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 46364. -/
noncomputable def v46364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384697 group7_384697_valid 0 ⟨7, 384697, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46365. -/
noncomputable def v46365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384697 group7_384697_valid 1 ⟨7, 384697, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46366. -/
noncomputable def v46366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384697 group7_384697_valid 2 ⟨7, 384697, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46367. -/
noncomputable def v46367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384697 group7_384697_valid 3 ⟨7, 384697, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46368. -/
noncomputable def v46368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384697 group7_384697_valid 4 ⟨7, 384697, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46369. -/
noncomputable def v46369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384697 group7_384697_valid 5 ⟨7, 384697, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46370. -/
noncomputable def v46370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384697 group7_384697_valid 6 ⟨7, 384697, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46371. -/
noncomputable def v46371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384697 group7_384697_valid 7 ⟨7, 384697, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46372. -/
noncomputable def v46372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384697 group7_384697_valid 8 ⟨7, 384697, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46373. -/
noncomputable def v46373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384697 group7_384697_valid 9 ⟨7, 384697, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46374. -/
noncomputable def v46374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384697 group7_384697_valid 10 ⟨7, 384697, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46375. -/
noncomputable def v46375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384697 group7_384697_valid 11 ⟨7, 384697, 3, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46376. -/
noncomputable def v46376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384697 group7_384697_valid 12 ⟨7, 384697, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46377. -/
noncomputable def v46377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384697 group7_384697_valid 13 ⟨7, 384697, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46378. -/
noncomputable def v46378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384697 group7_384697_valid 14 ⟨7, 384697, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46379. -/
noncomputable def v46379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384697 group7_384697_valid 15 ⟨7, 384697, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46380. -/
noncomputable def v46380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384697 group7_384697_valid 16 ⟨7, 384697, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46381. -/
noncomputable def v46381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384697 group7_384697_valid 17 ⟨7, 384697, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46382. -/
noncomputable def v46382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384697 group7_384697_valid 18 ⟨7, 384697, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46383. -/
noncomputable def v46383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384697 group7_384697_valid 19 ⟨7, 384697, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46384. -/
noncomputable def v46384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384697 group7_384697_valid 20 ⟨7, 384697, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46385. -/
noncomputable def v46385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384697 group7_384697_valid 21 ⟨7, 384697, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46386. -/
noncomputable def v46386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384697 group7_384697_valid 22 ⟨7, 384697, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46387. -/
noncomputable def v46387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384697 group7_384697_valid 23 ⟨7, 384697, 4, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46388. -/
noncomputable def v46388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384697 group7_384697_valid 24 ⟨7, 384697, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46389. -/
noncomputable def v46389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384697 group7_384697_valid 25 ⟨7, 384697, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46390. -/
noncomputable def v46390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384697 group7_384697_valid 26 ⟨7, 384697, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46391. -/
noncomputable def v46391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384697 group7_384697_valid 27 ⟨7, 384697, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46392. -/
noncomputable def v46392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384697 group7_384697_valid 28 ⟨7, 384697, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46393. -/
noncomputable def v46393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384697 group7_384697_valid 29 ⟨7, 384697, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 384699. -/
noncomputable def group7Mask384699 : List PatternKey := [⟨7, 384699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 384699, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384699, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384699, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384699, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384699, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384699, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384699, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384699, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384699, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384699, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384699, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384699, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384699, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384699, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384699, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384699, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384699, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384699, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384699, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384699, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384699, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384699, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384699, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384699, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384699, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384699, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384699, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384699, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_384699_valid : ∀ k ∈ group7Mask384699, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (384699 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 46394. -/
noncomputable def v46394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 0 ⟨7, 384699, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46395. -/
noncomputable def v46395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 1 ⟨7, 384699, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46396. -/
noncomputable def v46396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 2 ⟨7, 384699, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46397. -/
noncomputable def v46397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 3 ⟨7, 384699, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46398. -/
noncomputable def v46398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 4 ⟨7, 384699, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46399. -/
noncomputable def v46399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 5 ⟨7, 384699, 0, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46400. -/
noncomputable def v46400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 6 ⟨7, 384699, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46401. -/
noncomputable def v46401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 7 ⟨7, 384699, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46402. -/
noncomputable def v46402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 8 ⟨7, 384699, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46403. -/
noncomputable def v46403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 9 ⟨7, 384699, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46404. -/
noncomputable def v46404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 10 ⟨7, 384699, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46405. -/
noncomputable def v46405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 11 ⟨7, 384699, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46406. -/
noncomputable def v46406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 12 ⟨7, 384699, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46407. -/
noncomputable def v46407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 13 ⟨7, 384699, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46408. -/
noncomputable def v46408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 14 ⟨7, 384699, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46409. -/
noncomputable def v46409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 15 ⟨7, 384699, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46410. -/
noncomputable def v46410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 16 ⟨7, 384699, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46411. -/
noncomputable def v46411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 17 ⟨7, 384699, 3, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46412. -/
noncomputable def v46412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 18 ⟨7, 384699, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46413. -/
noncomputable def v46413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 19 ⟨7, 384699, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46414. -/
noncomputable def v46414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 20 ⟨7, 384699, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46415. -/
noncomputable def v46415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 21 ⟨7, 384699, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46416. -/
noncomputable def v46416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 22 ⟨7, 384699, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46417. -/
noncomputable def v46417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 23 ⟨7, 384699, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46418. -/
noncomputable def v46418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 24 ⟨7, 384699, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46419. -/
noncomputable def v46419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 25 ⟨7, 384699, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46420. -/
noncomputable def v46420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 26 ⟨7, 384699, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46421. -/
noncomputable def v46421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 27 ⟨7, 384699, 5, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46422. -/
noncomputable def v46422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 28 ⟨7, 384699, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46423. -/
noncomputable def v46423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 29 ⟨7, 384699, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46424. -/
noncomputable def v46424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 30 ⟨7, 384699, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46425. -/
noncomputable def v46425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 31 ⟨7, 384699, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46426. -/
noncomputable def v46426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 32 ⟨7, 384699, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46427. -/
noncomputable def v46427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 33 ⟨7, 384699, 7, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46428. -/
noncomputable def v46428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 34 ⟨7, 384699, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46429. -/
noncomputable def v46429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 35 ⟨7, 384699, 7, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46430. -/
noncomputable def v46430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 36 ⟨7, 384699, 7, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46431. -/
noncomputable def v46431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 37 ⟨7, 384699, 7, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46432. -/
noncomputable def v46432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 38 ⟨7, 384699, 7, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46433. -/
noncomputable def v46433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 39 ⟨7, 384699, 7, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46434. -/
noncomputable def v46434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 40 ⟨7, 384699, 7, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46435. -/
noncomputable def v46435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 41 ⟨7, 384699, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46436. -/
noncomputable def v46436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 42 ⟨7, 384699, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46437. -/
noncomputable def v46437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 43 ⟨7, 384699, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46438. -/
noncomputable def v46438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 44 ⟨7, 384699, 9, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46439. -/
noncomputable def v46439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 45 ⟨7, 384699, 9, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46440. -/
noncomputable def v46440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 46 ⟨7, 384699, 9, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46441. -/
noncomputable def v46441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 47 ⟨7, 384699, 9, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46442. -/
noncomputable def v46442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 48 ⟨7, 384699, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46443. -/
noncomputable def v46443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 49 ⟨7, 384699, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46444. -/
noncomputable def v46444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 50 ⟨7, 384699, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46445. -/
noncomputable def v46445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 51 ⟨7, 384699, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46446. -/
noncomputable def v46446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 52 ⟨7, 384699, 10, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46447. -/
noncomputable def v46447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 53 ⟨7, 384699, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46448. -/
noncomputable def v46448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 54 ⟨7, 384699, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46449. -/
noncomputable def v46449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 55 ⟨7, 384699, 15, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46450. -/
noncomputable def v46450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384699 group7_384699_valid 56 ⟨7, 384699, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 384701. -/
noncomputable def group7Mask384701 : List PatternKey := [⟨7, 384701, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 384701, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384701, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384701, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384701, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384701, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384701, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384701, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384701, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384701, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384701, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384701, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384701, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384701, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384701, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384701, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384701, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384701, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384701, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384701, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384701, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384701, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384701, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384701, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384701, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384701, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384701, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384701, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384701, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384701, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384701, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384701, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384701, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384701, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384701, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384701, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384701, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384701, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384701, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384701, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384701, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384701, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384701, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384701, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384701, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384701, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384701, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384701, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384701, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384701, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384701, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384701, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384701, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384701, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384701, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_384701_valid : ∀ k ∈ group7Mask384701, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (384701 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 46451. -/
noncomputable def v46451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 0 ⟨7, 384701, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46452. -/
noncomputable def v46452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 1 ⟨7, 384701, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46453. -/
noncomputable def v46453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 2 ⟨7, 384701, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46454. -/
noncomputable def v46454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 3 ⟨7, 384701, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46455. -/
noncomputable def v46455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 4 ⟨7, 384701, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46456. -/
noncomputable def v46456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 5 ⟨7, 384701, 0, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46457. -/
noncomputable def v46457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 6 ⟨7, 384701, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46458. -/
noncomputable def v46458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 7 ⟨7, 384701, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46459. -/
noncomputable def v46459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 8 ⟨7, 384701, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46460. -/
noncomputable def v46460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 9 ⟨7, 384701, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46461. -/
noncomputable def v46461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 10 ⟨7, 384701, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46462. -/
noncomputable def v46462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 11 ⟨7, 384701, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46463. -/
noncomputable def v46463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 12 ⟨7, 384701, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46464. -/
noncomputable def v46464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 13 ⟨7, 384701, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46465. -/
noncomputable def v46465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 14 ⟨7, 384701, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46466. -/
noncomputable def v46466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 15 ⟨7, 384701, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46467. -/
noncomputable def v46467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 16 ⟨7, 384701, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46468. -/
noncomputable def v46468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 17 ⟨7, 384701, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46469. -/
noncomputable def v46469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 18 ⟨7, 384701, 2, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46470. -/
noncomputable def v46470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 19 ⟨7, 384701, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46471. -/
noncomputable def v46471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 20 ⟨7, 384701, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46472. -/
noncomputable def v46472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 21 ⟨7, 384701, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46473. -/
noncomputable def v46473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 22 ⟨7, 384701, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46474. -/
noncomputable def v46474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 23 ⟨7, 384701, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46475. -/
noncomputable def v46475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 24 ⟨7, 384701, 3, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46476. -/
noncomputable def v46476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 25 ⟨7, 384701, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46477. -/
noncomputable def v46477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 26 ⟨7, 384701, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46478. -/
noncomputable def v46478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 27 ⟨7, 384701, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46479. -/
noncomputable def v46479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 28 ⟨7, 384701, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46480. -/
noncomputable def v46480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 29 ⟨7, 384701, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46481. -/
noncomputable def v46481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 30 ⟨7, 384701, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46482. -/
noncomputable def v46482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 31 ⟨7, 384701, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46483. -/
noncomputable def v46483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 32 ⟨7, 384701, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46484. -/
noncomputable def v46484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 33 ⟨7, 384701, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46485. -/
noncomputable def v46485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 34 ⟨7, 384701, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46486. -/
noncomputable def v46486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 35 ⟨7, 384701, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46487. -/
noncomputable def v46487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 36 ⟨7, 384701, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46488. -/
noncomputable def v46488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 37 ⟨7, 384701, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46489. -/
noncomputable def v46489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 38 ⟨7, 384701, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46490. -/
noncomputable def v46490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 39 ⟨7, 384701, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46491. -/
noncomputable def v46491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 40 ⟨7, 384701, 4, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46492. -/
noncomputable def v46492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 41 ⟨7, 384701, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46493. -/
noncomputable def v46493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 42 ⟨7, 384701, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46494. -/
noncomputable def v46494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 43 ⟨7, 384701, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46495. -/
noncomputable def v46495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 44 ⟨7, 384701, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46496. -/
noncomputable def v46496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 45 ⟨7, 384701, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46497. -/
noncomputable def v46497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 46 ⟨7, 384701, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46498. -/
noncomputable def v46498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 47 ⟨7, 384701, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46499. -/
noncomputable def v46499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 48 ⟨7, 384701, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46500. -/
noncomputable def v46500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 49 ⟨7, 384701, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46501. -/
noncomputable def v46501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 50 ⟨7, 384701, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46502. -/
noncomputable def v46502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 51 ⟨7, 384701, 9, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46503. -/
noncomputable def v46503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 52 ⟨7, 384701, 9, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46504. -/
noncomputable def v46504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 53 ⟨7, 384701, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46505. -/
noncomputable def v46505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 54 ⟨7, 384701, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46506. -/
noncomputable def v46506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 55 ⟨7, 384701, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46507. -/
noncomputable def v46507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384701 group7_384701_valid 56 ⟨7, 384701, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 384703. -/
noncomputable def group7Mask384703 : List PatternKey := [⟨7, 384703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 384703, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384703, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_384703_valid : ∀ k ∈ group7Mask384703, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (384703 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 46508. -/
noncomputable def v46508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 0 ⟨7, 384703, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46509. -/
noncomputable def v46509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 1 ⟨7, 384703, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46510. -/
noncomputable def v46510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 2 ⟨7, 384703, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46511. -/
noncomputable def v46511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 3 ⟨7, 384703, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46512. -/
noncomputable def v46512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 4 ⟨7, 384703, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46513. -/
noncomputable def v46513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 5 ⟨7, 384703, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46514. -/
noncomputable def v46514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 6 ⟨7, 384703, 0, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46515. -/
noncomputable def v46515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 7 ⟨7, 384703, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46516. -/
noncomputable def v46516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 8 ⟨7, 384703, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46517. -/
noncomputable def v46517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 9 ⟨7, 384703, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46518. -/
noncomputable def v46518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 10 ⟨7, 384703, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46519. -/
noncomputable def v46519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 11 ⟨7, 384703, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46520. -/
noncomputable def v46520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 12 ⟨7, 384703, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46521. -/
noncomputable def v46521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 13 ⟨7, 384703, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46522. -/
noncomputable def v46522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 14 ⟨7, 384703, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46523. -/
noncomputable def v46523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 15 ⟨7, 384703, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46524. -/
noncomputable def v46524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 16 ⟨7, 384703, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46525. -/
noncomputable def v46525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 17 ⟨7, 384703, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46526. -/
noncomputable def v46526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 18 ⟨7, 384703, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46527. -/
noncomputable def v46527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 19 ⟨7, 384703, 2, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46528. -/
noncomputable def v46528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 20 ⟨7, 384703, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46529. -/
noncomputable def v46529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 21 ⟨7, 384703, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46530. -/
noncomputable def v46530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 22 ⟨7, 384703, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46531. -/
noncomputable def v46531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 23 ⟨7, 384703, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46532. -/
noncomputable def v46532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 24 ⟨7, 384703, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46533. -/
noncomputable def v46533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 25 ⟨7, 384703, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46534. -/
noncomputable def v46534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 26 ⟨7, 384703, 3, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46535. -/
noncomputable def v46535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 27 ⟨7, 384703, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46536. -/
noncomputable def v46536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 28 ⟨7, 384703, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46537. -/
noncomputable def v46537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 29 ⟨7, 384703, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46538. -/
noncomputable def v46538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 30 ⟨7, 384703, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46539. -/
noncomputable def v46539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 31 ⟨7, 384703, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46540. -/
noncomputable def v46540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 32 ⟨7, 384703, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46541. -/
noncomputable def v46541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 33 ⟨7, 384703, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46542. -/
noncomputable def v46542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 34 ⟨7, 384703, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46543. -/
noncomputable def v46543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 35 ⟨7, 384703, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46544. -/
noncomputable def v46544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 36 ⟨7, 384703, 5, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46545. -/
noncomputable def v46545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 37 ⟨7, 384703, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46546. -/
noncomputable def v46546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 38 ⟨7, 384703, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46547. -/
noncomputable def v46547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 39 ⟨7, 384703, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46548. -/
noncomputable def v46548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 40 ⟨7, 384703, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46549. -/
noncomputable def v46549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 41 ⟨7, 384703, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46550. -/
noncomputable def v46550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 42 ⟨7, 384703, 7, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46551. -/
noncomputable def v46551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 43 ⟨7, 384703, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46552. -/
noncomputable def v46552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 44 ⟨7, 384703, 7, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46553. -/
noncomputable def v46553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 45 ⟨7, 384703, 7, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46554. -/
noncomputable def v46554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 46 ⟨7, 384703, 7, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46555. -/
noncomputable def v46555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 47 ⟨7, 384703, 7, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46556. -/
noncomputable def v46556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 48 ⟨7, 384703, 7, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46557. -/
noncomputable def v46557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 49 ⟨7, 384703, 7, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46558. -/
noncomputable def v46558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 50 ⟨7, 384703, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46559. -/
noncomputable def v46559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 51 ⟨7, 384703, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46560. -/
noncomputable def v46560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 52 ⟨7, 384703, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46561. -/
noncomputable def v46561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 53 ⟨7, 384703, 9, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46562. -/
noncomputable def v46562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 54 ⟨7, 384703, 9, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46563. -/
noncomputable def v46563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 55 ⟨7, 384703, 9, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46564. -/
noncomputable def v46564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 56 ⟨7, 384703, 9, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46565. -/
noncomputable def v46565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 57 ⟨7, 384703, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46566. -/
noncomputable def v46566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 58 ⟨7, 384703, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46567. -/
noncomputable def v46567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 59 ⟨7, 384703, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46568. -/
noncomputable def v46568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 60 ⟨7, 384703, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46569. -/
noncomputable def v46569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 61 ⟨7, 384703, 10, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46570. -/
noncomputable def v46570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 62 ⟨7, 384703, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46571. -/
noncomputable def v46571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 63 ⟨7, 384703, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46572. -/
noncomputable def v46572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 64 ⟨7, 384703, 15, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46573. -/
noncomputable def v46573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384703 group7_384703_valid 65 ⟨7, 384703, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 384763. -/
noncomputable def group7Mask384763 : List PatternKey := [⟨7, 384763, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 384763, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384763, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384763, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384763, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384763, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384763, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384763, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384763, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384763, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384763, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384763, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384763, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384763, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384763, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384763, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384763, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384763, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384763, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384763, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384763, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384763, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384763, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384763, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384763, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384763, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_384763_valid : ∀ k ∈ group7Mask384763, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (384763 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 46574. -/
noncomputable def v46574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384763 group7_384763_valid 0 ⟨7, 384763, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46575. -/
noncomputable def v46575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384763 group7_384763_valid 1 ⟨7, 384763, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46576. -/
noncomputable def v46576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384763 group7_384763_valid 2 ⟨7, 384763, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46577. -/
noncomputable def v46577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384763 group7_384763_valid 3 ⟨7, 384763, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46578. -/
noncomputable def v46578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384763 group7_384763_valid 4 ⟨7, 384763, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46579. -/
noncomputable def v46579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384763 group7_384763_valid 5 ⟨7, 384763, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46580. -/
noncomputable def v46580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384763 group7_384763_valid 6 ⟨7, 384763, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46581. -/
noncomputable def v46581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384763 group7_384763_valid 7 ⟨7, 384763, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46582. -/
noncomputable def v46582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384763 group7_384763_valid 8 ⟨7, 384763, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46583. -/
noncomputable def v46583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384763 group7_384763_valid 9 ⟨7, 384763, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46584. -/
noncomputable def v46584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384763 group7_384763_valid 10 ⟨7, 384763, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46585. -/
noncomputable def v46585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384763 group7_384763_valid 11 ⟨7, 384763, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46586. -/
noncomputable def v46586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384763 group7_384763_valid 12 ⟨7, 384763, 3, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46587. -/
noncomputable def v46587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384763 group7_384763_valid 13 ⟨7, 384763, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46588. -/
noncomputable def v46588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384763 group7_384763_valid 14 ⟨7, 384763, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46589. -/
noncomputable def v46589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384763 group7_384763_valid 15 ⟨7, 384763, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46590. -/
noncomputable def v46590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384763 group7_384763_valid 16 ⟨7, 384763, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46591. -/
noncomputable def v46591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384763 group7_384763_valid 17 ⟨7, 384763, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46592. -/
noncomputable def v46592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384763 group7_384763_valid 18 ⟨7, 384763, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46593. -/
noncomputable def v46593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384763 group7_384763_valid 19 ⟨7, 384763, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46594. -/
noncomputable def v46594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384763 group7_384763_valid 20 ⟨7, 384763, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46595. -/
noncomputable def v46595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384763 group7_384763_valid 21 ⟨7, 384763, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46596. -/
noncomputable def v46596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384763 group7_384763_valid 22 ⟨7, 384763, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46597. -/
noncomputable def v46597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384763 group7_384763_valid 23 ⟨7, 384763, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46598. -/
noncomputable def v46598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384763 group7_384763_valid 24 ⟨7, 384763, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46599. -/
noncomputable def v46599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384763 group7_384763_valid 25 ⟨7, 384763, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 384764. -/
noncomputable def group7Mask384764 : List PatternKey := [⟨7, 384764, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 384764, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384764, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384764, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384764, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384764, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384764, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384764, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384764, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384764, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384764, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384764, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384764, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384764, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384764, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384764, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384764, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384764, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384764, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384764, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384764, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384764, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384764, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384764, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384764, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384764, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384764, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384764, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384764, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384764, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384764, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_384764_valid : ∀ k ∈ group7Mask384764, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (384764 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 46600. -/
noncomputable def v46600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 0 ⟨7, 384764, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46601. -/
noncomputable def v46601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 1 ⟨7, 384764, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46602. -/
noncomputable def v46602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 2 ⟨7, 384764, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46603. -/
noncomputable def v46603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 3 ⟨7, 384764, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46604. -/
noncomputable def v46604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 4 ⟨7, 384764, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46605. -/
noncomputable def v46605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 5 ⟨7, 384764, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46606. -/
noncomputable def v46606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 6 ⟨7, 384764, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46607. -/
noncomputable def v46607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 7 ⟨7, 384764, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46608. -/
noncomputable def v46608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 8 ⟨7, 384764, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46609. -/
noncomputable def v46609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 9 ⟨7, 384764, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46610. -/
noncomputable def v46610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 10 ⟨7, 384764, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46611. -/
noncomputable def v46611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 11 ⟨7, 384764, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46612. -/
noncomputable def v46612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 12 ⟨7, 384764, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46613. -/
noncomputable def v46613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 13 ⟨7, 384764, 3, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46614. -/
noncomputable def v46614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 14 ⟨7, 384764, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46615. -/
noncomputable def v46615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 15 ⟨7, 384764, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46616. -/
noncomputable def v46616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 16 ⟨7, 384764, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46617. -/
noncomputable def v46617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 17 ⟨7, 384764, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46618. -/
noncomputable def v46618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 18 ⟨7, 384764, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46619. -/
noncomputable def v46619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 19 ⟨7, 384764, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46620. -/
noncomputable def v46620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 20 ⟨7, 384764, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46621. -/
noncomputable def v46621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 21 ⟨7, 384764, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46622. -/
noncomputable def v46622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 22 ⟨7, 384764, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46623. -/
noncomputable def v46623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 23 ⟨7, 384764, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46624. -/
noncomputable def v46624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 24 ⟨7, 384764, 5, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46625. -/
noncomputable def v46625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 25 ⟨7, 384764, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46626. -/
noncomputable def v46626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 26 ⟨7, 384764, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46627. -/
noncomputable def v46627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 27 ⟨7, 384764, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46628. -/
noncomputable def v46628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 28 ⟨7, 384764, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46629. -/
noncomputable def v46629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 29 ⟨7, 384764, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46630. -/
noncomputable def v46630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 30 ⟨7, 384764, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46631. -/
noncomputable def v46631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 31 ⟨7, 384764, 6, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46632. -/
noncomputable def v46632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 32 ⟨7, 384764, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46633. -/
noncomputable def v46633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 33 ⟨7, 384764, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46634. -/
noncomputable def v46634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 34 ⟨7, 384764, 6, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46635. -/
noncomputable def v46635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 35 ⟨7, 384764, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46636. -/
noncomputable def v46636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 36 ⟨7, 384764, 7, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46637. -/
noncomputable def v46637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 37 ⟨7, 384764, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46638. -/
noncomputable def v46638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 38 ⟨7, 384764, 7, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46639. -/
noncomputable def v46639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 39 ⟨7, 384764, 7, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46640. -/
noncomputable def v46640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 40 ⟨7, 384764, 7, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46641. -/
noncomputable def v46641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 41 ⟨7, 384764, 7, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46642. -/
noncomputable def v46642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 42 ⟨7, 384764, 7, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46643. -/
noncomputable def v46643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 43 ⟨7, 384764, 7, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46644. -/
noncomputable def v46644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 44 ⟨7, 384764, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46645. -/
noncomputable def v46645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 45 ⟨7, 384764, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46646. -/
noncomputable def v46646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 46 ⟨7, 384764, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46647. -/
noncomputable def v46647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 47 ⟨7, 384764, 9, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46648. -/
noncomputable def v46648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 48 ⟨7, 384764, 9, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46649. -/
noncomputable def v46649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 49 ⟨7, 384764, 9, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46650. -/
noncomputable def v46650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 50 ⟨7, 384764, 9, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46651. -/
noncomputable def v46651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 51 ⟨7, 384764, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46652. -/
noncomputable def v46652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 52 ⟨7, 384764, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46653. -/
noncomputable def v46653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 53 ⟨7, 384764, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46654. -/
noncomputable def v46654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 54 ⟨7, 384764, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46655. -/
noncomputable def v46655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 55 ⟨7, 384764, 10, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46656. -/
noncomputable def v46656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 56 ⟨7, 384764, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46657. -/
noncomputable def v46657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 57 ⟨7, 384764, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46658. -/
noncomputable def v46658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 58 ⟨7, 384764, 15, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46659. -/
noncomputable def v46659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384764 group7_384764_valid 59 ⟨7, 384764, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 384765. -/
noncomputable def group7Mask384765 : List PatternKey := [⟨7, 384765, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 384765, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384765, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_384765_valid : ∀ k ∈ group7Mask384765, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (384765 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 46660. -/
noncomputable def v46660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 0 ⟨7, 384765, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46661. -/
noncomputable def v46661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 1 ⟨7, 384765, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46662. -/
noncomputable def v46662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 2 ⟨7, 384765, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46663. -/
noncomputable def v46663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 3 ⟨7, 384765, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46664. -/
noncomputable def v46664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 4 ⟨7, 384765, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46665. -/
noncomputable def v46665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 5 ⟨7, 384765, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46666. -/
noncomputable def v46666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 6 ⟨7, 384765, 0, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46667. -/
noncomputable def v46667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 7 ⟨7, 384765, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46668. -/
noncomputable def v46668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 8 ⟨7, 384765, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46669. -/
noncomputable def v46669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 9 ⟨7, 384765, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46670. -/
noncomputable def v46670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 10 ⟨7, 384765, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46671. -/
noncomputable def v46671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 11 ⟨7, 384765, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46672. -/
noncomputable def v46672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 12 ⟨7, 384765, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46673. -/
noncomputable def v46673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 13 ⟨7, 384765, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46674. -/
noncomputable def v46674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 14 ⟨7, 384765, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46675. -/
noncomputable def v46675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 15 ⟨7, 384765, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46676. -/
noncomputable def v46676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 16 ⟨7, 384765, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46677. -/
noncomputable def v46677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 17 ⟨7, 384765, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46678. -/
noncomputable def v46678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 18 ⟨7, 384765, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46679. -/
noncomputable def v46679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 19 ⟨7, 384765, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46680. -/
noncomputable def v46680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 20 ⟨7, 384765, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46681. -/
noncomputable def v46681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 21 ⟨7, 384765, 2, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46682. -/
noncomputable def v46682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 22 ⟨7, 384765, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46683. -/
noncomputable def v46683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 23 ⟨7, 384765, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46684. -/
noncomputable def v46684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 24 ⟨7, 384765, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46685. -/
noncomputable def v46685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 25 ⟨7, 384765, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46686. -/
noncomputable def v46686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 26 ⟨7, 384765, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46687. -/
noncomputable def v46687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 27 ⟨7, 384765, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46688. -/
noncomputable def v46688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 28 ⟨7, 384765, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46689. -/
noncomputable def v46689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 29 ⟨7, 384765, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46690. -/
noncomputable def v46690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 30 ⟨7, 384765, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46691. -/
noncomputable def v46691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 31 ⟨7, 384765, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46692. -/
noncomputable def v46692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 32 ⟨7, 384765, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46693. -/
noncomputable def v46693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 33 ⟨7, 384765, 3, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46694. -/
noncomputable def v46694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 34 ⟨7, 384765, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46695. -/
noncomputable def v46695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 35 ⟨7, 384765, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46696. -/
noncomputable def v46696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 36 ⟨7, 384765, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46697. -/
noncomputable def v46697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 37 ⟨7, 384765, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46698. -/
noncomputable def v46698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 38 ⟨7, 384765, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46699. -/
noncomputable def v46699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 39 ⟨7, 384765, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46700. -/
noncomputable def v46700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 40 ⟨7, 384765, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46701. -/
noncomputable def v46701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 41 ⟨7, 384765, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46702. -/
noncomputable def v46702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 42 ⟨7, 384765, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46703. -/
noncomputable def v46703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 43 ⟨7, 384765, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46704. -/
noncomputable def v46704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 44 ⟨7, 384765, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46705. -/
noncomputable def v46705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 45 ⟨7, 384765, 4, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46706. -/
noncomputable def v46706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 46 ⟨7, 384765, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46707. -/
noncomputable def v46707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 47 ⟨7, 384765, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46708. -/
noncomputable def v46708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 48 ⟨7, 384765, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46709. -/
noncomputable def v46709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 49 ⟨7, 384765, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46710. -/
noncomputable def v46710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 50 ⟨7, 384765, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46711. -/
noncomputable def v46711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 51 ⟨7, 384765, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46712. -/
noncomputable def v46712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 52 ⟨7, 384765, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46713. -/
noncomputable def v46713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 53 ⟨7, 384765, 4, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46714. -/
noncomputable def v46714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 54 ⟨7, 384765, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46715. -/
noncomputable def v46715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 55 ⟨7, 384765, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46716. -/
noncomputable def v46716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 56 ⟨7, 384765, 5, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46717. -/
noncomputable def v46717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 57 ⟨7, 384765, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46718. -/
noncomputable def v46718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 58 ⟨7, 384765, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46719. -/
noncomputable def v46719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 59 ⟨7, 384765, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46720. -/
noncomputable def v46720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 60 ⟨7, 384765, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46721. -/
noncomputable def v46721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 61 ⟨7, 384765, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46722. -/
noncomputable def v46722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 62 ⟨7, 384765, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46723. -/
noncomputable def v46723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 63 ⟨7, 384765, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46724. -/
noncomputable def v46724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 64 ⟨7, 384765, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46725. -/
noncomputable def v46725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 65 ⟨7, 384765, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46726. -/
noncomputable def v46726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 66 ⟨7, 384765, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46727. -/
noncomputable def v46727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 67 ⟨7, 384765, 6, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46728. -/
noncomputable def v46728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 68 ⟨7, 384765, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46729. -/
noncomputable def v46729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 69 ⟨7, 384765, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46730. -/
noncomputable def v46730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 70 ⟨7, 384765, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46731. -/
noncomputable def v46731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 71 ⟨7, 384765, 6, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46732. -/
noncomputable def v46732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 72 ⟨7, 384765, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46733. -/
noncomputable def v46733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 73 ⟨7, 384765, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46734. -/
noncomputable def v46734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 74 ⟨7, 384765, 6, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46735. -/
noncomputable def v46735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 75 ⟨7, 384765, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46736. -/
noncomputable def v46736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 76 ⟨7, 384765, 7, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46737. -/
noncomputable def v46737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 77 ⟨7, 384765, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46738. -/
noncomputable def v46738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 78 ⟨7, 384765, 7, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46739. -/
noncomputable def v46739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 79 ⟨7, 384765, 7, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46740. -/
noncomputable def v46740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 80 ⟨7, 384765, 7, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46741. -/
noncomputable def v46741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 81 ⟨7, 384765, 7, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46742. -/
noncomputable def v46742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 82 ⟨7, 384765, 7, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46743. -/
noncomputable def v46743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 83 ⟨7, 384765, 7, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46744. -/
noncomputable def v46744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 84 ⟨7, 384765, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46745. -/
noncomputable def v46745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 85 ⟨7, 384765, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46746. -/
noncomputable def v46746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 86 ⟨7, 384765, 9, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46747. -/
noncomputable def v46747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 87 ⟨7, 384765, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46748. -/
noncomputable def v46748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 88 ⟨7, 384765, 9, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46749. -/
noncomputable def v46749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 89 ⟨7, 384765, 9, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46750. -/
noncomputable def v46750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 90 ⟨7, 384765, 9, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46751. -/
noncomputable def v46751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 91 ⟨7, 384765, 9, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46752. -/
noncomputable def v46752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 92 ⟨7, 384765, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46753. -/
noncomputable def v46753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 93 ⟨7, 384765, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46754. -/
noncomputable def v46754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 94 ⟨7, 384765, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46755. -/
noncomputable def v46755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 95 ⟨7, 384765, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46756. -/
noncomputable def v46756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 96 ⟨7, 384765, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46757. -/
noncomputable def v46757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 97 ⟨7, 384765, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46758. -/
noncomputable def v46758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 98 ⟨7, 384765, 10, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46759. -/
noncomputable def v46759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 99 ⟨7, 384765, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46760. -/
noncomputable def v46760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 100 ⟨7, 384765, 11, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46761. -/
noncomputable def v46761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 101 ⟨7, 384765, 11, 14, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46762. -/
noncomputable def v46762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 102 ⟨7, 384765, 11, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46763. -/
noncomputable def v46763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 103 ⟨7, 384765, 11, 16, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46764. -/
noncomputable def v46764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 104 ⟨7, 384765, 11, 18, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46765. -/
noncomputable def v46765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 105 ⟨7, 384765, 12, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46766. -/
noncomputable def v46766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 106 ⟨7, 384765, 12, 14, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46767. -/
noncomputable def v46767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 107 ⟨7, 384765, 12, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46768. -/
noncomputable def v46768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 108 ⟨7, 384765, 12, 16, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46769. -/
noncomputable def v46769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 109 ⟨7, 384765, 12, 18, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46770. -/
noncomputable def v46770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 110 ⟨7, 384765, 14, 14, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46771. -/
noncomputable def v46771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 111 ⟨7, 384765, 14, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46772. -/
noncomputable def v46772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 112 ⟨7, 384765, 14, 16, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46773. -/
noncomputable def v46773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 113 ⟨7, 384765, 14, 18, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46774. -/
noncomputable def v46774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 114 ⟨7, 384765, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46775. -/
noncomputable def v46775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 115 ⟨7, 384765, 15, 16, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46776. -/
noncomputable def v46776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 116 ⟨7, 384765, 15, 18, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46777. -/
noncomputable def v46777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 117 ⟨7, 384765, 16, 16, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46778. -/
noncomputable def v46778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 118 ⟨7, 384765, 16, 18, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46779. -/
noncomputable def v46779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384765 group7_384765_valid 119 ⟨7, 384765, 18, 18, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 384767. -/
noncomputable def group7Mask384767 : List PatternKey := [⟨7, 384767, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 384767, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    384767, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_384767_valid : ∀ k ∈ group7Mask384767, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (384767 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 46780. -/
noncomputable def v46780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 0 ⟨7, 384767, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46781. -/
noncomputable def v46781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 1 ⟨7, 384767, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46782. -/
noncomputable def v46782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 2 ⟨7, 384767, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46783. -/
noncomputable def v46783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 3 ⟨7, 384767, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46784. -/
noncomputable def v46784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 4 ⟨7, 384767, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46785. -/
noncomputable def v46785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 5 ⟨7, 384767, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46786. -/
noncomputable def v46786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 6 ⟨7, 384767, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46787. -/
noncomputable def v46787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 7 ⟨7, 384767, 0, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46788. -/
noncomputable def v46788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 8 ⟨7, 384767, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46789. -/
noncomputable def v46789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 9 ⟨7, 384767, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46790. -/
noncomputable def v46790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 10 ⟨7, 384767, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46791. -/
noncomputable def v46791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 11 ⟨7, 384767, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46792. -/
noncomputable def v46792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 12 ⟨7, 384767, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46793. -/
noncomputable def v46793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 13 ⟨7, 384767, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46794. -/
noncomputable def v46794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 14 ⟨7, 384767, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46795. -/
noncomputable def v46795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 15 ⟨7, 384767, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46796. -/
noncomputable def v46796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 16 ⟨7, 384767, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46797. -/
noncomputable def v46797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 17 ⟨7, 384767, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46798. -/
noncomputable def v46798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 18 ⟨7, 384767, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46799. -/
noncomputable def v46799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 19 ⟨7, 384767, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46800. -/
noncomputable def v46800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 20 ⟨7, 384767, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46801. -/
noncomputable def v46801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 21 ⟨7, 384767, 2, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46802. -/
noncomputable def v46802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 22 ⟨7, 384767, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46803. -/
noncomputable def v46803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 23 ⟨7, 384767, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46804. -/
noncomputable def v46804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 24 ⟨7, 384767, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46805. -/
noncomputable def v46805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 25 ⟨7, 384767, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46806. -/
noncomputable def v46806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 26 ⟨7, 384767, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46807. -/
noncomputable def v46807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 27 ⟨7, 384767, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46808. -/
noncomputable def v46808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 28 ⟨7, 384767, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46809. -/
noncomputable def v46809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 29 ⟨7, 384767, 3, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46810. -/
noncomputable def v46810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 30 ⟨7, 384767, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46811. -/
noncomputable def v46811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 31 ⟨7, 384767, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46812. -/
noncomputable def v46812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 32 ⟨7, 384767, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46813. -/
noncomputable def v46813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 33 ⟨7, 384767, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46814. -/
noncomputable def v46814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 34 ⟨7, 384767, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46815. -/
noncomputable def v46815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 35 ⟨7, 384767, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46816. -/
noncomputable def v46816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 36 ⟨7, 384767, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46817. -/
noncomputable def v46817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 37 ⟨7, 384767, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46818. -/
noncomputable def v46818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 38 ⟨7, 384767, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46819. -/
noncomputable def v46819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 39 ⟨7, 384767, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46820. -/
noncomputable def v46820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 40 ⟨7, 384767, 5, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46821. -/
noncomputable def v46821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 41 ⟨7, 384767, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46822. -/
noncomputable def v46822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 42 ⟨7, 384767, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46823. -/
noncomputable def v46823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 43 ⟨7, 384767, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46824. -/
noncomputable def v46824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 44 ⟨7, 384767, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46825. -/
noncomputable def v46825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 45 ⟨7, 384767, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46826. -/
noncomputable def v46826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 46 ⟨7, 384767, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46827. -/
noncomputable def v46827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 47 ⟨7, 384767, 6, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46828. -/
noncomputable def v46828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 48 ⟨7, 384767, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46829. -/
noncomputable def v46829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 49 ⟨7, 384767, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46830. -/
noncomputable def v46830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 50 ⟨7, 384767, 6, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46831. -/
noncomputable def v46831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 51 ⟨7, 384767, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46832. -/
noncomputable def v46832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 52 ⟨7, 384767, 7, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46833. -/
noncomputable def v46833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 53 ⟨7, 384767, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46834. -/
noncomputable def v46834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 54 ⟨7, 384767, 7, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46835. -/
noncomputable def v46835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 55 ⟨7, 384767, 7, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46836. -/
noncomputable def v46836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 56 ⟨7, 384767, 7, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46837. -/
noncomputable def v46837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 57 ⟨7, 384767, 7, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46838. -/
noncomputable def v46838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 58 ⟨7, 384767, 7, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46839. -/
noncomputable def v46839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 59 ⟨7, 384767, 7, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46840. -/
noncomputable def v46840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 60 ⟨7, 384767, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46841. -/
noncomputable def v46841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 61 ⟨7, 384767, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46842. -/
noncomputable def v46842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 62 ⟨7, 384767, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46843. -/
noncomputable def v46843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 63 ⟨7, 384767, 9, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46844. -/
noncomputable def v46844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 64 ⟨7, 384767, 9, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46845. -/
noncomputable def v46845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 65 ⟨7, 384767, 9, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46846. -/
noncomputable def v46846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 66 ⟨7, 384767, 9, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46847. -/
noncomputable def v46847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 67 ⟨7, 384767, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46848. -/
noncomputable def v46848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 68 ⟨7, 384767, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46849. -/
noncomputable def v46849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 69 ⟨7, 384767, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46850. -/
noncomputable def v46850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 70 ⟨7, 384767, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46851. -/
noncomputable def v46851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 71 ⟨7, 384767, 10, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46852. -/
noncomputable def v46852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 72 ⟨7, 384767, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46853. -/
noncomputable def v46853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 73 ⟨7, 384767, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46854. -/
noncomputable def v46854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 74 ⟨7, 384767, 15, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46855. -/
noncomputable def v46855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask384767 group7_384767_valid 75 ⟨7, 384767, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
end EN.Certificate.SharedKeys
