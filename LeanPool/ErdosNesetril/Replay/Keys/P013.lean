/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The verified pattern and serialization equality for canonical key entry 06207. -/
noncomputable def v06207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 0 ⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06208. -/
noncomputable def v06208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 1 ⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06209. -/
noncomputable def v06209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 2 ⟨6, 762, 1, 1, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06210. -/
noncomputable def v06210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 3 ⟨6, 762, 1, 1, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06211. -/
noncomputable def v06211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 4 ⟨6, 762, 1, 1, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06212. -/
noncomputable def v06212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 5 ⟨6, 762, 1, 1, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06213. -/
noncomputable def v06213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 6 ⟨6, 762, 1, 1, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06214. -/
noncomputable def v06214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 7 ⟨6, 762, 1, 3, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06215. -/
noncomputable def v06215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 8 ⟨6, 762, 1, 3, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06216. -/
noncomputable def v06216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 9 ⟨6, 762, 1, 3, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06217. -/
noncomputable def v06217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 10 ⟨6, 762, 1, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06218. -/
noncomputable def v06218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 11 ⟨6, 762, 1, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06219. -/
noncomputable def v06219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 12 ⟨6, 762, 1, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06220. -/
noncomputable def v06220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 13 ⟨6, 762, 1, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06221. -/
noncomputable def v06221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 14 ⟨6, 762, 1, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06222. -/
noncomputable def v06222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 15 ⟨6, 762, 1, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06223. -/
noncomputable def v06223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 16 ⟨6, 762, 1, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06224. -/
noncomputable def v06224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 17 ⟨6, 762, 1, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06225. -/
noncomputable def v06225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 18 ⟨6, 762, 1, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06226. -/
noncomputable def v06226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 19 ⟨6, 762, 1, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06227. -/
noncomputable def v06227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 20 ⟨6, 762, 1, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06228. -/
noncomputable def v06228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 21 ⟨6, 762, 1, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06229. -/
noncomputable def v06229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 22 ⟨6, 762, 1, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06230. -/
noncomputable def v06230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 23 ⟨6, 762, 1, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06231. -/
noncomputable def v06231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 24 ⟨6, 762, 1, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06232. -/
noncomputable def v06232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 25 ⟨6, 762, 1, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06233. -/
noncomputable def v06233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 26 ⟨6, 762, 1, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06234. -/
noncomputable def v06234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 27 ⟨6, 762, 1, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06235. -/
noncomputable def v06235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 28 ⟨6, 762, 1, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06236. -/
noncomputable def v06236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 29 ⟨6, 762, 1, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06237. -/
noncomputable def v06237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 30 ⟨6, 762, 1, 6, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06238. -/
noncomputable def v06238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 31 ⟨6, 762, 1, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06239. -/
noncomputable def v06239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 32 ⟨6, 762, 1, 6, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06240. -/
noncomputable def v06240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 33 ⟨6, 762, 1, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06241. -/
noncomputable def v06241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 34 ⟨6, 762, 1, 6, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06242. -/
noncomputable def v06242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 35 ⟨6, 762, 1, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06243. -/
noncomputable def v06243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 36 ⟨6, 762, 1, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06244. -/
noncomputable def v06244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 37 ⟨6, 762, 1, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06245. -/
noncomputable def v06245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 38 ⟨6, 762, 1, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06246. -/
noncomputable def v06246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 39 ⟨6, 762, 1, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06247. -/
noncomputable def v06247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 40 ⟨6, 762, 1, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06248. -/
noncomputable def v06248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 41 ⟨6, 762, 1, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06249. -/
noncomputable def v06249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 42 ⟨6, 762, 1, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06250. -/
noncomputable def v06250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 43 ⟨6, 762, 1, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06251. -/
noncomputable def v06251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 44 ⟨6, 762, 1, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06252. -/
noncomputable def v06252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 45 ⟨6, 762, 1, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06253. -/
noncomputable def v06253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 46 ⟨6, 762, 1, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06254. -/
noncomputable def v06254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 47 ⟨6, 762, 1, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06255. -/
noncomputable def v06255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 48 ⟨6, 762, 1, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06256. -/
noncomputable def v06256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 49 ⟨6, 762, 3, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06257. -/
noncomputable def v06257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 50 ⟨6, 762, 3, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06258. -/
noncomputable def v06258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 51 ⟨6, 762, 3, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06259. -/
noncomputable def v06259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 52 ⟨6, 762, 3, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06260. -/
noncomputable def v06260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 53 ⟨6, 762, 3, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06261. -/
noncomputable def v06261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 54 ⟨6, 762, 3, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06262. -/
noncomputable def v06262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 55 ⟨6, 762, 3, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06263. -/
noncomputable def v06263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 56 ⟨6, 762, 3, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06264. -/
noncomputable def v06264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 57 ⟨6, 762, 3, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06265. -/
noncomputable def v06265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 58 ⟨6, 762, 3, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06266. -/
noncomputable def v06266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 59 ⟨6, 762, 3, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06267. -/
noncomputable def v06267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 60 ⟨6, 762, 3, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06268. -/
noncomputable def v06268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 61 ⟨6, 762, 3, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06269. -/
noncomputable def v06269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 62 ⟨6, 762, 3, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06270. -/
noncomputable def v06270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 63 ⟨6, 762, 3, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06271. -/
noncomputable def v06271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 64 ⟨6, 762, 3, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06272. -/
noncomputable def v06272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 65 ⟨6, 762, 3, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06273. -/
noncomputable def v06273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 66 ⟨6, 762, 3, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06274. -/
noncomputable def v06274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 67 ⟨6, 762, 3, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06275. -/
noncomputable def v06275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 68 ⟨6, 762, 3, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06276. -/
noncomputable def v06276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 69 ⟨6, 762, 3, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06277. -/
noncomputable def v06277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 70 ⟨6, 762, 3, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06278. -/
noncomputable def v06278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 71 ⟨6, 762, 3, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06279. -/
noncomputable def v06279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 72 ⟨6, 762, 3, 6, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06280. -/
noncomputable def v06280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 73 ⟨6, 762, 3, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06281. -/
noncomputable def v06281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 74 ⟨6, 762, 3, 6, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06282. -/
noncomputable def v06282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 75 ⟨6, 762, 3, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06283. -/
noncomputable def v06283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 76 ⟨6, 762, 3, 6, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06284. -/
noncomputable def v06284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 77 ⟨6, 762, 3, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06285. -/
noncomputable def v06285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 78 ⟨6, 762, 3, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06286. -/
noncomputable def v06286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 79 ⟨6, 762, 3, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06287. -/
noncomputable def v06287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 80 ⟨6, 762, 3, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06288. -/
noncomputable def v06288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 81 ⟨6, 762, 3, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06289. -/
noncomputable def v06289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 82 ⟨6, 762, 3, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06290. -/
noncomputable def v06290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 83 ⟨6, 762, 3, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06291. -/
noncomputable def v06291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 84 ⟨6, 762, 3, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06292. -/
noncomputable def v06292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 85 ⟨6, 762, 3, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06293. -/
noncomputable def v06293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 86 ⟨6, 762, 3, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06294. -/
noncomputable def v06294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 87 ⟨6, 762, 3, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06295. -/
noncomputable def v06295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 88 ⟨6, 762, 3, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06296. -/
noncomputable def v06296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 89 ⟨6, 762, 3, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06297. -/
noncomputable def v06297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 90 ⟨6, 762, 3, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06298. -/
noncomputable def v06298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 91 ⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06299. -/
noncomputable def v06299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 92 ⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06300. -/
noncomputable def v06300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 93 ⟨6, 762, 4, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06301. -/
noncomputable def v06301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 94 ⟨6, 762, 4, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06302. -/
noncomputable def v06302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 95 ⟨6, 762, 4, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06303. -/
noncomputable def v06303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 96 ⟨6, 762, 4, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06304. -/
noncomputable def v06304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 97 ⟨6, 762, 4, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06305. -/
noncomputable def v06305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 98 ⟨6, 762, 4, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06306. -/
noncomputable def v06306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 99 ⟨6, 762, 4, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06307. -/
noncomputable def v06307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 100 ⟨6, 762, 4, 5, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06308. -/
noncomputable def v06308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 101 ⟨6, 762, 4, 5, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06309. -/
noncomputable def v06309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 102 ⟨6, 762, 4, 5, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06310. -/
noncomputable def v06310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 103 ⟨6, 762, 4, 5, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06311. -/
noncomputable def v06311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 104 ⟨6, 762, 4, 5, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06312. -/
noncomputable def v06312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 105 ⟨6, 762, 4, 6, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06313. -/
noncomputable def v06313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 106 ⟨6, 762, 4, 6, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06314. -/
noncomputable def v06314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 107 ⟨6, 762, 4, 6, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06315. -/
noncomputable def v06315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 108 ⟨6, 762, 4, 6, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06316. -/
noncomputable def v06316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 109 ⟨6, 762, 4, 6, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06317. -/
noncomputable def v06317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 110 ⟨6, 762, 4, 6, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06318. -/
noncomputable def v06318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 111 ⟨6, 762, 4, 6, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06319. -/
noncomputable def v06319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 112 ⟨6, 762, 4, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06320. -/
noncomputable def v06320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 113 ⟨6, 762, 4, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06321. -/
noncomputable def v06321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 114 ⟨6, 762, 4, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06322. -/
noncomputable def v06322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 115 ⟨6, 762, 4, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06323. -/
noncomputable def v06323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 116 ⟨6, 762, 4, 7, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06324. -/
noncomputable def v06324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 117 ⟨6, 762, 4, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06325. -/
noncomputable def v06325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 118 ⟨6, 762, 4, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06326. -/
noncomputable def v06326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 119 ⟨6, 762, 4, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06327. -/
noncomputable def v06327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 120 ⟨6, 762, 4, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06328. -/
noncomputable def v06328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 121 ⟨6, 762, 4, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06329. -/
noncomputable def v06329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 122 ⟨6, 762, 4, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06330. -/
noncomputable def v06330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 123 ⟨6, 762, 4, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06331. -/
noncomputable def v06331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 124 ⟨6, 762, 4, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06332. -/
noncomputable def v06332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 125 ⟨6, 762, 4, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06333. -/
noncomputable def v06333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 126 ⟨6, 762, 5, 5, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06334. -/
noncomputable def v06334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 127 ⟨6, 762, 5, 5, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06335. -/
noncomputable def v06335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 128 ⟨6, 762, 5, 5, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06336. -/
noncomputable def v06336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 129 ⟨6, 762, 5, 5, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06337. -/
noncomputable def v06337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 130 ⟨6, 762, 5, 5, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06338. -/
noncomputable def v06338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 131 ⟨6, 762, 5, 5, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06339. -/
noncomputable def v06339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 132 ⟨6, 762, 5, 5, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06340. -/
noncomputable def v06340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 133 ⟨6, 762, 5, 6, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06341. -/
noncomputable def v06341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 134 ⟨6, 762, 5, 6, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06342. -/
noncomputable def v06342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 135 ⟨6, 762, 5, 6, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06343. -/
noncomputable def v06343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 136 ⟨6, 762, 5, 6, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06344. -/
noncomputable def v06344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 137 ⟨6, 762, 5, 6, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06345. -/
noncomputable def v06345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 138 ⟨6, 762, 5, 6, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06346. -/
noncomputable def v06346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 139 ⟨6, 762, 5, 6, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06347. -/
noncomputable def v06347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 140 ⟨6, 762, 5, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06348. -/
noncomputable def v06348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 141 ⟨6, 762, 5, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06349. -/
noncomputable def v06349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 142 ⟨6, 762, 5, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06350. -/
noncomputable def v06350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 143 ⟨6, 762, 5, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06351. -/
noncomputable def v06351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 144 ⟨6, 762, 5, 7, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06352. -/
noncomputable def v06352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 145 ⟨6, 762, 5, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06353. -/
noncomputable def v06353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 146 ⟨6, 762, 5, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06354. -/
noncomputable def v06354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 147 ⟨6, 762, 5, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06355. -/
noncomputable def v06355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 148 ⟨6, 762, 5, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06356. -/
noncomputable def v06356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 149 ⟨6, 762, 5, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06357. -/
noncomputable def v06357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 150 ⟨6, 762, 5, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06358. -/
noncomputable def v06358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 151 ⟨6, 762, 5, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06359. -/
noncomputable def v06359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 152 ⟨6, 762, 5, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06360. -/
noncomputable def v06360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 153 ⟨6, 762, 5, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06361. -/
noncomputable def v06361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 154 ⟨6, 762, 6, 6, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06362. -/
noncomputable def v06362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 155 ⟨6, 762, 6, 6, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06363. -/
noncomputable def v06363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 156 ⟨6, 762, 6, 6, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06364. -/
noncomputable def v06364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 157 ⟨6, 762, 6, 6, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06365. -/
noncomputable def v06365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 158 ⟨6, 762, 6, 6, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06366. -/
noncomputable def v06366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 159 ⟨6, 762, 6, 6, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06367. -/
noncomputable def v06367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 160 ⟨6, 762, 6, 6, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06368. -/
noncomputable def v06368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 161 ⟨6, 762, 6, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06369. -/
noncomputable def v06369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 162 ⟨6, 762, 6, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06370. -/
noncomputable def v06370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 163 ⟨6, 762, 6, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06371. -/
noncomputable def v06371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 164 ⟨6, 762, 6, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06372. -/
noncomputable def v06372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 165 ⟨6, 762, 6, 7, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06373. -/
noncomputable def v06373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 166 ⟨6, 762, 6, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06374. -/
noncomputable def v06374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 167 ⟨6, 762, 6, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06375. -/
noncomputable def v06375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 168 ⟨6, 762, 6, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06376. -/
noncomputable def v06376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 169 ⟨6, 762, 6, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06377. -/
noncomputable def v06377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 170 ⟨6, 762, 6, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06378. -/
noncomputable def v06378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 171 ⟨6, 762, 6, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06379. -/
noncomputable def v06379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 172 ⟨6, 762, 6, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06380. -/
noncomputable def v06380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 173 ⟨6, 762, 6, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06381. -/
noncomputable def v06381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 174 ⟨6, 762, 6, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06382. -/
noncomputable def v06382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 175 ⟨6, 762, 7, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06383. -/
noncomputable def v06383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 176 ⟨6, 762, 7, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06384. -/
noncomputable def v06384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 177 ⟨6, 762, 7, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06385. -/
noncomputable def v06385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 178 ⟨6, 762, 7, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06386. -/
noncomputable def v06386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 179 ⟨6, 762, 7, 7, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06387. -/
noncomputable def v06387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 180 ⟨6, 762, 7, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06388. -/
noncomputable def v06388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 181 ⟨6, 762, 7, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06389. -/
noncomputable def v06389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 182 ⟨6, 762, 7, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06390. -/
noncomputable def v06390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 183 ⟨6, 762, 7, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06391. -/
noncomputable def v06391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 184 ⟨6, 762, 7, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06392. -/
noncomputable def v06392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 185 ⟨6, 762, 7, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06393. -/
noncomputable def v06393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 186 ⟨6, 762, 7, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06394. -/
noncomputable def v06394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 187 ⟨6, 762, 7, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06395. -/
noncomputable def v06395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 188 ⟨6, 762, 7, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06396. -/
noncomputable def v06396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 189 ⟨6, 762, 9, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06397. -/
noncomputable def v06397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 190 ⟨6, 762, 9, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06398. -/
noncomputable def v06398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 191 ⟨6, 762, 9, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06399. -/
noncomputable def v06399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 192 ⟨6, 762, 9, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06400. -/
noncomputable def v06400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 193 ⟨6, 762, 9, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06401. -/
noncomputable def v06401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 194 ⟨6, 762, 9, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06402. -/
noncomputable def v06402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys762
    EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid 195 ⟨6, 762, 9, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06403. -/
noncomputable def v06403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 0 ⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06404. -/
noncomputable def v06404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 1 ⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06405. -/
noncomputable def v06405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 2 ⟨6, 763, 0, 0, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06406. -/
noncomputable def v06406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 3 ⟨6, 763, 0, 0, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06407. -/
noncomputable def v06407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 4 ⟨6, 763, 0, 0, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06408. -/
noncomputable def v06408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 5 ⟨6, 763, 0, 0, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06409. -/
noncomputable def v06409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 6 ⟨6, 763, 0, 0, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06410. -/
noncomputable def v06410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 7 ⟨6, 763, 0, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06411. -/
noncomputable def v06411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 8 ⟨6, 763, 0, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06412. -/
noncomputable def v06412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 9 ⟨6, 763, 0, 1, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06413. -/
noncomputable def v06413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 10 ⟨6, 763, 0, 1, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06414. -/
noncomputable def v06414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 11 ⟨6, 763, 0, 1, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06415. -/
noncomputable def v06415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 12 ⟨6, 763, 0, 1, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06416. -/
noncomputable def v06416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 13 ⟨6, 763, 0, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06417. -/
noncomputable def v06417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 14 ⟨6, 763, 0, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06418. -/
noncomputable def v06418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 15 ⟨6, 763, 0, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06419. -/
noncomputable def v06419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 16 ⟨6, 763, 0, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06420. -/
noncomputable def v06420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 17 ⟨6, 763, 0, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06421. -/
noncomputable def v06421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 18 ⟨6, 763, 0, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06422. -/
noncomputable def v06422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 19 ⟨6, 763, 0, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06423. -/
noncomputable def v06423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 20 ⟨6, 763, 0, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06424. -/
noncomputable def v06424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 21 ⟨6, 763, 0, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06425. -/
noncomputable def v06425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 22 ⟨6, 763, 0, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06426. -/
noncomputable def v06426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 23 ⟨6, 763, 0, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06427. -/
noncomputable def v06427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 24 ⟨6, 763, 0, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06428. -/
noncomputable def v06428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 25 ⟨6, 763, 0, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06429. -/
noncomputable def v06429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 26 ⟨6, 763, 0, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06430. -/
noncomputable def v06430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 27 ⟨6, 763, 0, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06431. -/
noncomputable def v06431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 28 ⟨6, 763, 0, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06432. -/
noncomputable def v06432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 29 ⟨6, 763, 0, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06433. -/
noncomputable def v06433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 30 ⟨6, 763, 0, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06434. -/
noncomputable def v06434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 31 ⟨6, 763, 0, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06435. -/
noncomputable def v06435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 32 ⟨6, 763, 0, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06436. -/
noncomputable def v06436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 33 ⟨6, 763, 0, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06437. -/
noncomputable def v06437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 34 ⟨6, 763, 0, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06438. -/
noncomputable def v06438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 35 ⟨6, 763, 0, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06439. -/
noncomputable def v06439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 36 ⟨6, 763, 0, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06440. -/
noncomputable def v06440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 37 ⟨6, 763, 0, 6, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06441. -/
noncomputable def v06441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 38 ⟨6, 763, 0, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06442. -/
noncomputable def v06442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 39 ⟨6, 763, 0, 6, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06443. -/
noncomputable def v06443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 40 ⟨6, 763, 0, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06444. -/
noncomputable def v06444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 41 ⟨6, 763, 0, 6, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06445. -/
noncomputable def v06445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 42 ⟨6, 763, 0, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06446. -/
noncomputable def v06446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 43 ⟨6, 763, 0, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06447. -/
noncomputable def v06447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 44 ⟨6, 763, 0, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06448. -/
noncomputable def v06448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 45 ⟨6, 763, 0, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06449. -/
noncomputable def v06449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 46 ⟨6, 763, 0, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06450. -/
noncomputable def v06450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 47 ⟨6, 763, 0, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06451. -/
noncomputable def v06451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 48 ⟨6, 763, 0, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06452. -/
noncomputable def v06452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 49 ⟨6, 763, 0, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06453. -/
noncomputable def v06453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 50 ⟨6, 763, 0, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06454. -/
noncomputable def v06454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 51 ⟨6, 763, 0, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06455. -/
noncomputable def v06455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 52 ⟨6, 763, 0, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06456. -/
noncomputable def v06456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 53 ⟨6, 763, 0, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06457. -/
noncomputable def v06457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 54 ⟨6, 763, 0, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06458. -/
noncomputable def v06458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 55 ⟨6, 763, 0, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06459. -/
noncomputable def v06459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 56 ⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06460. -/
noncomputable def v06460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 57 ⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06461. -/
noncomputable def v06461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 58 ⟨6, 763, 1, 1, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06462. -/
noncomputable def v06462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 59 ⟨6, 763, 1, 1, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06463. -/
noncomputable def v06463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 60 ⟨6, 763, 1, 1, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06464. -/
noncomputable def v06464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 61 ⟨6, 763, 1, 1, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06465. -/
noncomputable def v06465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 62 ⟨6, 763, 1, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06466. -/
noncomputable def v06466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 63 ⟨6, 763, 1, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06467. -/
noncomputable def v06467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 64 ⟨6, 763, 1, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06468. -/
noncomputable def v06468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 65 ⟨6, 763, 1, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06469. -/
noncomputable def v06469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 66 ⟨6, 763, 1, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06470. -/
noncomputable def v06470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 67 ⟨6, 763, 1, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06471. -/
noncomputable def v06471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 68 ⟨6, 763, 1, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06472. -/
noncomputable def v06472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 69 ⟨6, 763, 1, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06473. -/
noncomputable def v06473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 70 ⟨6, 763, 1, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06474. -/
noncomputable def v06474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 71 ⟨6, 763, 1, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06475. -/
noncomputable def v06475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 72 ⟨6, 763, 1, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06476. -/
noncomputable def v06476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 73 ⟨6, 763, 1, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06477. -/
noncomputable def v06477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 74 ⟨6, 763, 1, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06478. -/
noncomputable def v06478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 75 ⟨6, 763, 1, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06479. -/
noncomputable def v06479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 76 ⟨6, 763, 1, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06480. -/
noncomputable def v06480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 77 ⟨6, 763, 1, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06481. -/
noncomputable def v06481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 78 ⟨6, 763, 1, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06482. -/
noncomputable def v06482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 79 ⟨6, 763, 1, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06483. -/
noncomputable def v06483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 80 ⟨6, 763, 1, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06484. -/
noncomputable def v06484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 81 ⟨6, 763, 1, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06485. -/
noncomputable def v06485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 82 ⟨6, 763, 1, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06486. -/
noncomputable def v06486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 83 ⟨6, 763, 1, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06487. -/
noncomputable def v06487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 84 ⟨6, 763, 1, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06488. -/
noncomputable def v06488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 85 ⟨6, 763, 1, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06489. -/
noncomputable def v06489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 86 ⟨6, 763, 1, 6, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06490. -/
noncomputable def v06490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 87 ⟨6, 763, 1, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06491. -/
noncomputable def v06491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 88 ⟨6, 763, 1, 6, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06492. -/
noncomputable def v06492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 89 ⟨6, 763, 1, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06493. -/
noncomputable def v06493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 90 ⟨6, 763, 1, 6, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06494. -/
noncomputable def v06494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 91 ⟨6, 763, 1, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06495. -/
noncomputable def v06495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 92 ⟨6, 763, 1, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06496. -/
noncomputable def v06496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 93 ⟨6, 763, 1, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06497. -/
noncomputable def v06497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 94 ⟨6, 763, 1, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06498. -/
noncomputable def v06498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 95 ⟨6, 763, 1, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06499. -/
noncomputable def v06499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 96 ⟨6, 763, 1, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06500. -/
noncomputable def v06500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 97 ⟨6, 763, 1, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06501. -/
noncomputable def v06501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 98 ⟨6, 763, 1, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06502. -/
noncomputable def v06502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 99 ⟨6, 763, 1, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06503. -/
noncomputable def v06503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 100 ⟨6, 763, 1, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06504. -/
noncomputable def v06504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 101 ⟨6, 763, 1, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06505. -/
noncomputable def v06505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 102 ⟨6, 763, 1, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06506. -/
noncomputable def v06506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 103 ⟨6, 763, 1, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06507. -/
noncomputable def v06507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 104 ⟨6, 763, 1, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06508. -/
noncomputable def v06508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 105 ⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06509. -/
noncomputable def v06509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 106 ⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06510. -/
noncomputable def v06510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 107 ⟨6, 763, 3, 3, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06511. -/
noncomputable def v06511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 108 ⟨6, 763, 3, 3, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06512. -/
noncomputable def v06512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 109 ⟨6, 763, 3, 3, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06513. -/
noncomputable def v06513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 110 ⟨6, 763, 3, 3, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06514. -/
noncomputable def v06514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 111 ⟨6, 763, 3, 3, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06515. -/
noncomputable def v06515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 112 ⟨6, 763, 3, 4, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06516. -/
noncomputable def v06516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 113 ⟨6, 763, 3, 4, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06517. -/
noncomputable def v06517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 114 ⟨6, 763, 3, 4, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06518. -/
noncomputable def v06518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 115 ⟨6, 763, 3, 4, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06519. -/
noncomputable def v06519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 116 ⟨6, 763, 3, 4, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06520. -/
noncomputable def v06520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 117 ⟨6, 763, 3, 4, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06521. -/
noncomputable def v06521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 118 ⟨6, 763, 3, 4, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06522. -/
noncomputable def v06522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 119 ⟨6, 763, 3, 5, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06523. -/
noncomputable def v06523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 120 ⟨6, 763, 3, 5, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06524. -/
noncomputable def v06524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 121 ⟨6, 763, 3, 5, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06525. -/
noncomputable def v06525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 122 ⟨6, 763, 3, 5, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06526. -/
noncomputable def v06526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 123 ⟨6, 763, 3, 5, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06527. -/
noncomputable def v06527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 124 ⟨6, 763, 3, 5, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06528. -/
noncomputable def v06528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 125 ⟨6, 763, 3, 5, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06529. -/
noncomputable def v06529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 126 ⟨6, 763, 3, 6, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06530. -/
noncomputable def v06530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 127 ⟨6, 763, 3, 6, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06531. -/
noncomputable def v06531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 128 ⟨6, 763, 3, 6, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06532. -/
noncomputable def v06532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 129 ⟨6, 763, 3, 6, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06533. -/
noncomputable def v06533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 130 ⟨6, 763, 3, 6, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06534. -/
noncomputable def v06534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 131 ⟨6, 763, 3, 6, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06535. -/
noncomputable def v06535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 132 ⟨6, 763, 3, 6, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06536. -/
noncomputable def v06536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 133 ⟨6, 763, 3, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06537. -/
noncomputable def v06537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 134 ⟨6, 763, 3, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06538. -/
noncomputable def v06538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 135 ⟨6, 763, 3, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06539. -/
noncomputable def v06539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 136 ⟨6, 763, 3, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06540. -/
noncomputable def v06540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 137 ⟨6, 763, 3, 7, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06541. -/
noncomputable def v06541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 138 ⟨6, 763, 3, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06542. -/
noncomputable def v06542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 139 ⟨6, 763, 3, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06543. -/
noncomputable def v06543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 140 ⟨6, 763, 3, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06544. -/
noncomputable def v06544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 141 ⟨6, 763, 3, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06545. -/
noncomputable def v06545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 142 ⟨6, 763, 3, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06546. -/
noncomputable def v06546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 143 ⟨6, 763, 3, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06547. -/
noncomputable def v06547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 144 ⟨6, 763, 3, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06548. -/
noncomputable def v06548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 145 ⟨6, 763, 3, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06549. -/
noncomputable def v06549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 146 ⟨6, 763, 3, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06550. -/
noncomputable def v06550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 147 ⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06551. -/
noncomputable def v06551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 148 ⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06552. -/
noncomputable def v06552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 149 ⟨6, 763, 4, 4, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06553. -/
noncomputable def v06553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 150 ⟨6, 763, 4, 4, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06554. -/
noncomputable def v06554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 151 ⟨6, 763, 4, 4, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06555. -/
noncomputable def v06555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 152 ⟨6, 763, 4, 4, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06556. -/
noncomputable def v06556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 153 ⟨6, 763, 4, 4, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06557. -/
noncomputable def v06557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 154 ⟨6, 763, 4, 5, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06558. -/
noncomputable def v06558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 155 ⟨6, 763, 4, 5, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06559. -/
noncomputable def v06559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 156 ⟨6, 763, 4, 5, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06560. -/
noncomputable def v06560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 157 ⟨6, 763, 4, 5, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06561. -/
noncomputable def v06561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 158 ⟨6, 763, 4, 5, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06562. -/
noncomputable def v06562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 159 ⟨6, 763, 4, 5, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06563. -/
noncomputable def v06563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 160 ⟨6, 763, 4, 5, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06564. -/
noncomputable def v06564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 161 ⟨6, 763, 4, 6, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06565. -/
noncomputable def v06565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 162 ⟨6, 763, 4, 6, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06566. -/
noncomputable def v06566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 163 ⟨6, 763, 4, 6, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06567. -/
noncomputable def v06567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 164 ⟨6, 763, 4, 6, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06568. -/
noncomputable def v06568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 165 ⟨6, 763, 4, 6, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06569. -/
noncomputable def v06569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 166 ⟨6, 763, 4, 6, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06570. -/
noncomputable def v06570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 167 ⟨6, 763, 4, 6, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06571. -/
noncomputable def v06571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 168 ⟨6, 763, 4, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06572. -/
noncomputable def v06572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 169 ⟨6, 763, 4, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06573. -/
noncomputable def v06573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 170 ⟨6, 763, 4, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06574. -/
noncomputable def v06574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 171 ⟨6, 763, 4, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06575. -/
noncomputable def v06575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 172 ⟨6, 763, 4, 7, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06576. -/
noncomputable def v06576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 173 ⟨6, 763, 4, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06577. -/
noncomputable def v06577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 174 ⟨6, 763, 4, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06578. -/
noncomputable def v06578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 175 ⟨6, 763, 4, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06579. -/
noncomputable def v06579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 176 ⟨6, 763, 4, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06580. -/
noncomputable def v06580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 177 ⟨6, 763, 4, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06581. -/
noncomputable def v06581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 178 ⟨6, 763, 4, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06582. -/
noncomputable def v06582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 179 ⟨6, 763, 4, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06583. -/
noncomputable def v06583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 180 ⟨6, 763, 4, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06584. -/
noncomputable def v06584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 181 ⟨6, 763, 4, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06585. -/
noncomputable def v06585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 182 ⟨6, 763, 5, 5, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06586. -/
noncomputable def v06586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 183 ⟨6, 763, 5, 5, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06587. -/
noncomputable def v06587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 184 ⟨6, 763, 5, 5, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06588. -/
noncomputable def v06588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 185 ⟨6, 763, 5, 5, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06589. -/
noncomputable def v06589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 186 ⟨6, 763, 5, 5, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06590. -/
noncomputable def v06590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 187 ⟨6, 763, 5, 5, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06591. -/
noncomputable def v06591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 188 ⟨6, 763, 5, 5, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06592. -/
noncomputable def v06592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 189 ⟨6, 763, 5, 6, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06593. -/
noncomputable def v06593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 190 ⟨6, 763, 5, 6, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06594. -/
noncomputable def v06594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 191 ⟨6, 763, 5, 6, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06595. -/
noncomputable def v06595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 192 ⟨6, 763, 5, 6, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06596. -/
noncomputable def v06596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 193 ⟨6, 763, 5, 6, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06597. -/
noncomputable def v06597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 194 ⟨6, 763, 5, 6, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06598. -/
noncomputable def v06598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 195 ⟨6, 763, 5, 6, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06599. -/
noncomputable def v06599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 196 ⟨6, 763, 5, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06600. -/
noncomputable def v06600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 197 ⟨6, 763, 5, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06601. -/
noncomputable def v06601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 198 ⟨6, 763, 5, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06602. -/
noncomputable def v06602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 199 ⟨6, 763, 5, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06603. -/
noncomputable def v06603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 200 ⟨6, 763, 5, 7, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06604. -/
noncomputable def v06604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 201 ⟨6, 763, 5, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06605. -/
noncomputable def v06605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 202 ⟨6, 763, 5, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06606. -/
noncomputable def v06606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 203 ⟨6, 763, 5, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06607. -/
noncomputable def v06607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 204 ⟨6, 763, 5, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06608. -/
noncomputable def v06608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 205 ⟨6, 763, 5, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06609. -/
noncomputable def v06609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 206 ⟨6, 763, 5, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06610. -/
noncomputable def v06610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 207 ⟨6, 763, 5, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06611. -/
noncomputable def v06611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 208 ⟨6, 763, 5, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06612. -/
noncomputable def v06612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 209 ⟨6, 763, 5, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06613. -/
noncomputable def v06613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 210 ⟨6, 763, 6, 6, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06614. -/
noncomputable def v06614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 211 ⟨6, 763, 6, 6, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06615. -/
noncomputable def v06615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 212 ⟨6, 763, 6, 6, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06616. -/
noncomputable def v06616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 213 ⟨6, 763, 6, 6, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06617. -/
noncomputable def v06617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 214 ⟨6, 763, 6, 6, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06618. -/
noncomputable def v06618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 215 ⟨6, 763, 6, 6, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06619. -/
noncomputable def v06619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 216 ⟨6, 763, 6, 6, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06620. -/
noncomputable def v06620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 217 ⟨6, 763, 6, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06621. -/
noncomputable def v06621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 218 ⟨6, 763, 6, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06622. -/
noncomputable def v06622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 219 ⟨6, 763, 6, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06623. -/
noncomputable def v06623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 220 ⟨6, 763, 6, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06624. -/
noncomputable def v06624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 221 ⟨6, 763, 6, 7, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06625. -/
noncomputable def v06625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 222 ⟨6, 763, 6, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06626. -/
noncomputable def v06626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 223 ⟨6, 763, 6, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06627. -/
noncomputable def v06627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 224 ⟨6, 763, 6, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06628. -/
noncomputable def v06628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 225 ⟨6, 763, 6, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06629. -/
noncomputable def v06629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 226 ⟨6, 763, 6, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06630. -/
noncomputable def v06630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 227 ⟨6, 763, 6, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06631. -/
noncomputable def v06631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 228 ⟨6, 763, 6, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06632. -/
noncomputable def v06632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 229 ⟨6, 763, 6, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06633. -/
noncomputable def v06633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 230 ⟨6, 763, 6, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06634. -/
noncomputable def v06634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 231 ⟨6, 763, 7, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06635. -/
noncomputable def v06635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 232 ⟨6, 763, 7, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06636. -/
noncomputable def v06636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 233 ⟨6, 763, 7, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06637. -/
noncomputable def v06637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 234 ⟨6, 763, 7, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06638. -/
noncomputable def v06638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 235 ⟨6, 763, 7, 7, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06639. -/
noncomputable def v06639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 236 ⟨6, 763, 7, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06640. -/
noncomputable def v06640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 237 ⟨6, 763, 7, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06641. -/
noncomputable def v06641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 238 ⟨6, 763, 7, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06642. -/
noncomputable def v06642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 239 ⟨6, 763, 7, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06643. -/
noncomputable def v06643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 240 ⟨6, 763, 7, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06644. -/
noncomputable def v06644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 241 ⟨6, 763, 7, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06645. -/
noncomputable def v06645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 242 ⟨6, 763, 7, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06646. -/
noncomputable def v06646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 243 ⟨6, 763, 7, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06647. -/
noncomputable def v06647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 244 ⟨6, 763, 7, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06648. -/
noncomputable def v06648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 245 ⟨6, 763, 9, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06649. -/
noncomputable def v06649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 246 ⟨6, 763, 9, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06650. -/
noncomputable def v06650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 247 ⟨6, 763, 9, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06651. -/
noncomputable def v06651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 248 ⟨6, 763, 9, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06652. -/
noncomputable def v06652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 249 ⟨6, 763, 9, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06653. -/
noncomputable def v06653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 250 ⟨6, 763, 9, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06654. -/
noncomputable def v06654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys763
    EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid 251 ⟨6, 763, 9, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06655. -/
noncomputable def v06655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 0 ⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06656. -/
noncomputable def v06656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 1 ⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06657. -/
noncomputable def v06657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 2 ⟨6, 766, 1, 1, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06658. -/
noncomputable def v06658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 3 ⟨6, 766, 1, 1, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06659. -/
noncomputable def v06659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 4 ⟨6, 766, 1, 1, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06660. -/
noncomputable def v06660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 5 ⟨6, 766, 1, 1, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06661. -/
noncomputable def v06661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 6 ⟨6, 766, 1, 1, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06662. -/
noncomputable def v06662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 7 ⟨6, 766, 1, 2, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06663. -/
noncomputable def v06663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 8 ⟨6, 766, 1, 2, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06664. -/
noncomputable def v06664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 9 ⟨6, 766, 1, 2, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 06665. -/
noncomputable def v06665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 10 ⟨6, 766, 1, 2, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06666. -/
noncomputable def v06666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 11 ⟨6, 766, 1, 2, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06667. -/
noncomputable def v06667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 12 ⟨6, 766, 1, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06668. -/
noncomputable def v06668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 13 ⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06669. -/
noncomputable def v06669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 14 ⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06670. -/
noncomputable def v06670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 15 ⟨6, 766, 1, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06671. -/
noncomputable def v06671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 16 ⟨6, 766, 1, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06672. -/
noncomputable def v06672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 17 ⟨6, 766, 1, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06673. -/
noncomputable def v06673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 18 ⟨6, 766, 1, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06674. -/
noncomputable def v06674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 19 ⟨6, 766, 1, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06675. -/
noncomputable def v06675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 20 ⟨6, 766, 1, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06676. -/
noncomputable def v06676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 21 ⟨6, 766, 1, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06677. -/
noncomputable def v06677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 22 ⟨6, 766, 1, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06678. -/
noncomputable def v06678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 23 ⟨6, 766, 1, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06679. -/
noncomputable def v06679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 24 ⟨6, 766, 1, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06680. -/
noncomputable def v06680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 25 ⟨6, 766, 1, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06681. -/
noncomputable def v06681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 26 ⟨6, 766, 1, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06682. -/
noncomputable def v06682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 27 ⟨6, 766, 1, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06683. -/
noncomputable def v06683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 28 ⟨6, 766, 1, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06684. -/
noncomputable def v06684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 29 ⟨6, 766, 1, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06685. -/
noncomputable def v06685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 30 ⟨6, 766, 1, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06686. -/
noncomputable def v06686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 31 ⟨6, 766, 1, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06687. -/
noncomputable def v06687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 32 ⟨6, 766, 1, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06688. -/
noncomputable def v06688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 33 ⟨6, 766, 1, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06689. -/
noncomputable def v06689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 34 ⟨6, 766, 1, 6, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06690. -/
noncomputable def v06690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 35 ⟨6, 766, 1, 6, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06691. -/
noncomputable def v06691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 36 ⟨6, 766, 1, 6, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06692. -/
noncomputable def v06692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 37 ⟨6, 766, 1, 6, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06693. -/
noncomputable def v06693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 38 ⟨6, 766, 1, 6, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06694. -/
noncomputable def v06694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 39 ⟨6, 766, 1, 6, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06695. -/
noncomputable def v06695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 40 ⟨6, 766, 1, 6, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06696. -/
noncomputable def v06696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 41 ⟨6, 766, 1, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06697. -/
noncomputable def v06697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 42 ⟨6, 766, 1, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06698. -/
noncomputable def v06698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 43 ⟨6, 766, 1, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06699. -/
noncomputable def v06699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 44 ⟨6, 766, 1, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06700. -/
noncomputable def v06700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 45 ⟨6, 766, 1, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06701. -/
noncomputable def v06701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 46 ⟨6, 766, 1, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06702. -/
noncomputable def v06702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 47 ⟨6, 766, 1, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06703. -/
noncomputable def v06703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 48 ⟨6, 766, 1, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06704. -/
noncomputable def v06704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 49 ⟨6, 766, 1, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06705. -/
noncomputable def v06705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 50 ⟨6, 766, 1, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06706. -/
noncomputable def v06706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 51 ⟨6, 766, 1, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06707. -/
noncomputable def v06707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 52 ⟨6, 766, 1, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06708. -/
noncomputable def v06708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 53 ⟨6, 766, 1, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06709. -/
noncomputable def v06709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 54 ⟨6, 766, 1, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06710. -/
noncomputable def v06710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 55 ⟨6, 766, 3, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06711. -/
noncomputable def v06711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 56 ⟨6, 766, 3, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06712. -/
noncomputable def v06712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 57 ⟨6, 766, 3, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06713. -/
noncomputable def v06713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 58 ⟨6, 766, 3, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06714. -/
noncomputable def v06714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 59 ⟨6, 766, 3, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06715. -/
noncomputable def v06715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 60 ⟨6, 766, 3, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06716. -/
noncomputable def v06716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 61 ⟨6, 766, 3, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06717. -/
noncomputable def v06717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 62 ⟨6, 766, 3, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06718. -/
noncomputable def v06718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 63 ⟨6, 766, 3, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06719. -/
noncomputable def v06719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 64 ⟨6, 766, 3, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06720. -/
noncomputable def v06720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 65 ⟨6, 766, 3, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06721. -/
noncomputable def v06721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 66 ⟨6, 766, 3, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06722. -/
noncomputable def v06722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 67 ⟨6, 766, 3, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06723. -/
noncomputable def v06723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 68 ⟨6, 766, 3, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06724. -/
noncomputable def v06724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 69 ⟨6, 766, 3, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06725. -/
noncomputable def v06725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 70 ⟨6, 766, 3, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06726. -/
noncomputable def v06726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 71 ⟨6, 766, 3, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06727. -/
noncomputable def v06727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 72 ⟨6, 766, 3, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06728. -/
noncomputable def v06728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 73 ⟨6, 766, 3, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06729. -/
noncomputable def v06729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 74 ⟨6, 766, 3, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06730. -/
noncomputable def v06730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 75 ⟨6, 766, 3, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06731. -/
noncomputable def v06731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 76 ⟨6, 766, 3, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06732. -/
noncomputable def v06732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 77 ⟨6, 766, 3, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06733. -/
noncomputable def v06733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 78 ⟨6, 766, 3, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06734. -/
noncomputable def v06734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 79 ⟨6, 766, 3, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06735. -/
noncomputable def v06735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 80 ⟨6, 766, 3, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06736. -/
noncomputable def v06736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 81 ⟨6, 766, 3, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06737. -/
noncomputable def v06737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 82 ⟨6, 766, 3, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06738. -/
noncomputable def v06738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 83 ⟨6, 766, 3, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06739. -/
noncomputable def v06739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 84 ⟨6, 766, 3, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06740. -/
noncomputable def v06740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 85 ⟨6, 766, 3, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06741. -/
noncomputable def v06741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 86 ⟨6, 766, 4, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06742. -/
noncomputable def v06742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 87 ⟨6, 766, 4, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06743. -/
noncomputable def v06743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 88 ⟨6, 766, 4, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06744. -/
noncomputable def v06744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 89 ⟨6, 766, 4, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06745. -/
noncomputable def v06745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 90 ⟨6, 766, 4, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06746. -/
noncomputable def v06746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 91 ⟨6, 766, 4, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06747. -/
noncomputable def v06747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 92 ⟨6, 766, 4, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06748. -/
noncomputable def v06748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 93 ⟨6, 766, 4, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06749. -/
noncomputable def v06749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 94 ⟨6, 766, 4, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06750. -/
noncomputable def v06750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 95 ⟨6, 766, 4, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06751. -/
noncomputable def v06751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 96 ⟨6, 766, 4, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06752. -/
noncomputable def v06752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 97 ⟨6, 766, 4, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06753. -/
noncomputable def v06753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 98 ⟨6, 766, 4, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06754. -/
noncomputable def v06754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 99 ⟨6, 766, 4, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06755. -/
noncomputable def v06755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 100 ⟨6, 766, 4, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06756. -/
noncomputable def v06756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 101 ⟨6, 766, 4, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06757. -/
noncomputable def v06757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 102 ⟨6, 766, 4, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06758. -/
noncomputable def v06758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 103 ⟨6, 766, 4, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06759. -/
noncomputable def v06759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 104 ⟨6, 766, 4, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06760. -/
noncomputable def v06760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 105 ⟨6, 766, 4, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06761. -/
noncomputable def v06761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 106 ⟨6, 766, 4, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06762. -/
noncomputable def v06762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 107 ⟨6, 766, 4, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06763. -/
noncomputable def v06763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 108 ⟨6, 766, 4, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06764. -/
noncomputable def v06764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 109 ⟨6, 766, 4, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06765. -/
noncomputable def v06765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 110 ⟨6, 766, 4, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06766. -/
noncomputable def v06766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 111 ⟨6, 766, 5, 5, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06767. -/
noncomputable def v06767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 112 ⟨6, 766, 5, 5, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06768. -/
noncomputable def v06768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 113 ⟨6, 766, 5, 5, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06769. -/
noncomputable def v06769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 114 ⟨6, 766, 5, 5, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06770. -/
noncomputable def v06770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 115 ⟨6, 766, 5, 5, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06771. -/
noncomputable def v06771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 116 ⟨6, 766, 5, 5, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06772. -/
noncomputable def v06772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 117 ⟨6, 766, 5, 5, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06773. -/
noncomputable def v06773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 118 ⟨6, 766, 5, 6, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06774. -/
noncomputable def v06774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 119 ⟨6, 766, 5, 6, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06775. -/
noncomputable def v06775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 120 ⟨6, 766, 5, 6, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06776. -/
noncomputable def v06776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 121 ⟨6, 766, 5, 6, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06777. -/
noncomputable def v06777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 122 ⟨6, 766, 5, 6, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06778. -/
noncomputable def v06778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 123 ⟨6, 766, 5, 6, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06779. -/
noncomputable def v06779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 124 ⟨6, 766, 5, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06780. -/
noncomputable def v06780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 125 ⟨6, 766, 5, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06781. -/
noncomputable def v06781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 126 ⟨6, 766, 5, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06782. -/
noncomputable def v06782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 127 ⟨6, 766, 5, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06783. -/
noncomputable def v06783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 128 ⟨6, 766, 5, 7, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06784. -/
noncomputable def v06784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 129 ⟨6, 766, 5, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06785. -/
noncomputable def v06785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 130 ⟨6, 766, 5, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06786. -/
noncomputable def v06786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 131 ⟨6, 766, 5, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06787. -/
noncomputable def v06787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 132 ⟨6, 766, 5, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06788. -/
noncomputable def v06788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 133 ⟨6, 766, 5, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06789. -/
noncomputable def v06789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 134 ⟨6, 766, 5, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06790. -/
noncomputable def v06790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 135 ⟨6, 766, 5, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06791. -/
noncomputable def v06791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 136 ⟨6, 766, 5, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06792. -/
noncomputable def v06792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 137 ⟨6, 766, 5, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06793. -/
noncomputable def v06793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 138 ⟨6, 766, 7, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06794. -/
noncomputable def v06794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 139 ⟨6, 766, 7, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06795. -/
noncomputable def v06795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 140 ⟨6, 766, 7, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06796. -/
noncomputable def v06796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 141 ⟨6, 766, 7, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06797. -/
noncomputable def v06797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 142 ⟨6, 766, 7, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06798. -/
noncomputable def v06798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 143 ⟨6, 766, 7, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06799. -/
noncomputable def v06799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 144 ⟨6, 766, 7, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06800. -/
noncomputable def v06800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 145 ⟨6, 766, 7, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06801. -/
noncomputable def v06801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 146 ⟨6, 766, 7, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06802. -/
noncomputable def v06802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 147 ⟨6, 766, 7, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06803. -/
noncomputable def v06803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 148 ⟨6, 766, 7, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06804. -/
noncomputable def v06804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 149 ⟨6, 766, 7, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06805. -/
noncomputable def v06805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 150 ⟨6, 766, 9, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06806. -/
noncomputable def v06806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 151 ⟨6, 766, 9, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06807. -/
noncomputable def v06807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 152 ⟨6, 766, 9, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06808. -/
noncomputable def v06808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 153 ⟨6, 766, 9, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06809. -/
noncomputable def v06809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 154 ⟨6, 766, 9, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 06810. -/
noncomputable def v06810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys766
    EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid 155 ⟨6, 766, 9, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
end EN.Certificate.SharedKeys
