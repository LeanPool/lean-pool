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
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044536
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044539

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The verified pattern and serialization equality for canonical key entry 29203. -/
noncomputable def v29203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 0 ⟨7, 44538, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29204. -/
noncomputable def v29204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 1 ⟨7, 44538, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29205. -/
noncomputable def v29205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 2 ⟨7, 44538, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29206. -/
noncomputable def v29206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 3 ⟨7, 44538, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29207. -/
noncomputable def v29207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 4 ⟨7, 44538, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29208. -/
noncomputable def v29208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 5 ⟨7, 44538, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29209. -/
noncomputable def v29209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 6 ⟨7, 44538, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29210. -/
noncomputable def v29210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 7 ⟨7, 44538, 1, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29211. -/
noncomputable def v29211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 8 ⟨7, 44538, 1, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29212. -/
noncomputable def v29212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 9 ⟨7, 44538, 1, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29213. -/
noncomputable def v29213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 10 ⟨7, 44538, 1, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29214. -/
noncomputable def v29214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 11 ⟨7, 44538, 3, 3, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29215. -/
noncomputable def v29215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 12 ⟨7, 44538, 3, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29216. -/
noncomputable def v29216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 13 ⟨7, 44538, 3, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29217. -/
noncomputable def v29217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 14 ⟨7, 44538, 3, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29218. -/
noncomputable def v29218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 15 ⟨7, 44538, 3, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29219. -/
noncomputable def v29219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 16 ⟨7, 44538, 3, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29220. -/
noncomputable def v29220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 17 ⟨7, 44538, 3, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29221. -/
noncomputable def v29221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 18 ⟨7, 44538, 3, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29222. -/
noncomputable def v29222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 19 ⟨7, 44538, 3, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29223. -/
noncomputable def v29223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 20 ⟨7, 44538, 3, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29224. -/
noncomputable def v29224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 21 ⟨7, 44538, 4, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29225. -/
noncomputable def v29225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 22 ⟨7, 44538, 4, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29226. -/
noncomputable def v29226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 23 ⟨7, 44538, 4, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29227. -/
noncomputable def v29227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 24 ⟨7, 44538, 4, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29228. -/
noncomputable def v29228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 25 ⟨7, 44538, 4, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29229. -/
noncomputable def v29229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 26 ⟨7, 44538, 4, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29230. -/
noncomputable def v29230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 27 ⟨7, 44538, 4, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29231. -/
noncomputable def v29231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 28 ⟨7, 44538, 4, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29232. -/
noncomputable def v29232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 29 ⟨7, 44538, 4, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29233. -/
noncomputable def v29233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 30 ⟨7, 44538, 5, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29234. -/
noncomputable def v29234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 31 ⟨7, 44538, 5, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29235. -/
noncomputable def v29235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 32 ⟨7, 44538, 5, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29236. -/
noncomputable def v29236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 33 ⟨7, 44538, 5, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29237. -/
noncomputable def v29237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 34 ⟨7, 44538, 5, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29238. -/
noncomputable def v29238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 35 ⟨7, 44538, 5, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29239. -/
noncomputable def v29239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 36 ⟨7, 44538, 5, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29240. -/
noncomputable def v29240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 37 ⟨7, 44538, 5, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29241. -/
noncomputable def v29241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 38 ⟨7, 44538, 6, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29242. -/
noncomputable def v29242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 39 ⟨7, 44538, 6, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29243. -/
noncomputable def v29243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 40 ⟨7, 44538, 6, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29244. -/
noncomputable def v29244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 41 ⟨7, 44538, 6, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29245. -/
noncomputable def v29245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 42 ⟨7, 44538, 6, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29246. -/
noncomputable def v29246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 43 ⟨7, 44538, 6, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29247. -/
noncomputable def v29247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 44 ⟨7, 44538, 6, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29248. -/
noncomputable def v29248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 45 ⟨7, 44538, 7, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29249. -/
noncomputable def v29249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 46 ⟨7, 44538, 7, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29250. -/
noncomputable def v29250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 47 ⟨7, 44538, 7, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29251. -/
noncomputable def v29251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 48 ⟨7, 44538, 7, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29252. -/
noncomputable def v29252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 49 ⟨7, 44538, 7, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29253. -/
noncomputable def v29253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 50 ⟨7, 44538, 7, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29254. -/
noncomputable def v29254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 51 ⟨7, 44538, 8, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29255. -/
noncomputable def v29255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 52 ⟨7, 44538, 8, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29256. -/
noncomputable def v29256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 53 ⟨7, 44538, 8, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29257. -/
noncomputable def v29257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 54 ⟨7, 44538, 8, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29258. -/
noncomputable def v29258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 55 ⟨7, 44538, 8, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29259. -/
noncomputable def v29259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 56 ⟨7, 44538, 10, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29260. -/
noncomputable def v29260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 57 ⟨7, 44538, 10, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29261. -/
noncomputable def v29261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 58 ⟨7, 44538, 10, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29262. -/
noncomputable def v29262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 59 ⟨7, 44538, 10, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29263. -/
noncomputable def v29263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 60 ⟨7, 44538, 11, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29264. -/
noncomputable def v29264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 61 ⟨7, 44538, 11, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29265. -/
noncomputable def v29265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 62 ⟨7, 44538, 11, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29266. -/
noncomputable def v29266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 63 ⟨7, 44538, 13, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29267. -/
noncomputable def v29267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 64 ⟨7, 44538, 13, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29268. -/
noncomputable def v29268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538
    EN.Certificate.ReplayTargetKeys.Mask0044538.keys44538_valid 65 ⟨7, 44538, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29269. -/
noncomputable def v29269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 0 ⟨7, 44539, 0, 0, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29270. -/
noncomputable def v29270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 1 ⟨7, 44539, 0, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29271. -/
noncomputable def v29271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 2 ⟨7, 44539, 0, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29272. -/
noncomputable def v29272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 3 ⟨7, 44539, 0, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29273. -/
noncomputable def v29273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 4 ⟨7, 44539, 0, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29274. -/
noncomputable def v29274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 5 ⟨7, 44539, 0, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29275. -/
noncomputable def v29275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 6 ⟨7, 44539, 0, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29276. -/
noncomputable def v29276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 7 ⟨7, 44539, 0, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29277. -/
noncomputable def v29277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 8 ⟨7, 44539, 0, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29278. -/
noncomputable def v29278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 9 ⟨7, 44539, 0, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29279. -/
noncomputable def v29279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 10 ⟨7, 44539, 0, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29280. -/
noncomputable def v29280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 11 ⟨7, 44539, 0, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29281. -/
noncomputable def v29281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 12 ⟨7, 44539, 1, 1, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29282. -/
noncomputable def v29282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 13 ⟨7, 44539, 1, 3, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29283. -/
noncomputable def v29283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 14 ⟨7, 44539, 1, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29284. -/
noncomputable def v29284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 15 ⟨7, 44539, 1, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29285. -/
noncomputable def v29285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 16 ⟨7, 44539, 1, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29286. -/
noncomputable def v29286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 17 ⟨7, 44539, 1, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29287. -/
noncomputable def v29287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 18 ⟨7, 44539, 1, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29288. -/
noncomputable def v29288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 19 ⟨7, 44539, 1, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29289. -/
noncomputable def v29289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 20 ⟨7, 44539, 1, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29290. -/
noncomputable def v29290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 21 ⟨7, 44539, 1, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29291. -/
noncomputable def v29291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 22 ⟨7, 44539, 1, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29292. -/
noncomputable def v29292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 23 ⟨7, 44539, 3, 3, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29293. -/
noncomputable def v29293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 24 ⟨7, 44539, 3, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29294. -/
noncomputable def v29294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 25 ⟨7, 44539, 3, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29295. -/
noncomputable def v29295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 26 ⟨7, 44539, 3, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29296. -/
noncomputable def v29296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 27 ⟨7, 44539, 3, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29297. -/
noncomputable def v29297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 28 ⟨7, 44539, 3, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29298. -/
noncomputable def v29298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 29 ⟨7, 44539, 3, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29299. -/
noncomputable def v29299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 30 ⟨7, 44539, 3, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29300. -/
noncomputable def v29300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 31 ⟨7, 44539, 3, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29301. -/
noncomputable def v29301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 32 ⟨7, 44539, 3, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29302. -/
noncomputable def v29302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 33 ⟨7, 44539, 4, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29303. -/
noncomputable def v29303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 34 ⟨7, 44539, 4, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29304. -/
noncomputable def v29304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 35 ⟨7, 44539, 4, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29305. -/
noncomputable def v29305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 36 ⟨7, 44539, 4, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29306. -/
noncomputable def v29306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 37 ⟨7, 44539, 4, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29307. -/
noncomputable def v29307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 38 ⟨7, 44539, 4, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29308. -/
noncomputable def v29308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 39 ⟨7, 44539, 4, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29309. -/
noncomputable def v29309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 40 ⟨7, 44539, 4, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29310. -/
noncomputable def v29310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 41 ⟨7, 44539, 4, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29311. -/
noncomputable def v29311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 42 ⟨7, 44539, 5, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29312. -/
noncomputable def v29312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 43 ⟨7, 44539, 5, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29313. -/
noncomputable def v29313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 44 ⟨7, 44539, 5, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29314. -/
noncomputable def v29314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 45 ⟨7, 44539, 5, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29315. -/
noncomputable def v29315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 46 ⟨7, 44539, 5, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29316. -/
noncomputable def v29316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 47 ⟨7, 44539, 5, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29317. -/
noncomputable def v29317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 48 ⟨7, 44539, 5, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29318. -/
noncomputable def v29318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 49 ⟨7, 44539, 5, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29319. -/
noncomputable def v29319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 50 ⟨7, 44539, 6, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29320. -/
noncomputable def v29320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 51 ⟨7, 44539, 6, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29321. -/
noncomputable def v29321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 52 ⟨7, 44539, 6, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29322. -/
noncomputable def v29322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 53 ⟨7, 44539, 6, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29323. -/
noncomputable def v29323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 54 ⟨7, 44539, 6, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29324. -/
noncomputable def v29324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 55 ⟨7, 44539, 6, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29325. -/
noncomputable def v29325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 56 ⟨7, 44539, 6, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29326. -/
noncomputable def v29326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 57 ⟨7, 44539, 7, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29327. -/
noncomputable def v29327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 58 ⟨7, 44539, 7, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29328. -/
noncomputable def v29328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 59 ⟨7, 44539, 7, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29329. -/
noncomputable def v29329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 60 ⟨7, 44539, 7, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29330. -/
noncomputable def v29330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 61 ⟨7, 44539, 7, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29331. -/
noncomputable def v29331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 62 ⟨7, 44539, 7, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29332. -/
noncomputable def v29332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 63 ⟨7, 44539, 8, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29333. -/
noncomputable def v29333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 64 ⟨7, 44539, 8, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29334. -/
noncomputable def v29334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 65 ⟨7, 44539, 8, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29335. -/
noncomputable def v29335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 66 ⟨7, 44539, 8, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29336. -/
noncomputable def v29336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 67 ⟨7, 44539, 8, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29337. -/
noncomputable def v29337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 68 ⟨7, 44539, 10, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29338. -/
noncomputable def v29338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 69 ⟨7, 44539, 10, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29339. -/
noncomputable def v29339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 70 ⟨7, 44539, 10, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29340. -/
noncomputable def v29340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 71 ⟨7, 44539, 10, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29341. -/
noncomputable def v29341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 72 ⟨7, 44539, 11, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29342. -/
noncomputable def v29342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 73 ⟨7, 44539, 11, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29343. -/
noncomputable def v29343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 74 ⟨7, 44539, 11, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29344. -/
noncomputable def v29344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 75 ⟨7, 44539, 13, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29345. -/
noncomputable def v29345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 76 ⟨7, 44539, 13, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29346. -/
noncomputable def v29346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539
    EN.Certificate.ReplayTargetKeys.Mask0044539.keys44539_valid 77 ⟨7, 44539, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44540. -/
noncomputable def group7Mask44540 : List PatternKey := [⟨7, 44540, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44540, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44540, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540,
    2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 2, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 2, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 3, 3, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 44540, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 3, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44540, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44540, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540,
    3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 3, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 4, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44540, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44540, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 44540, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44540, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540,
    5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 5, 8, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 5, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44540, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44540, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 6, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44540, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44540, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540,
    6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 7, 8,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 7, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 7, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 44540, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44540, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 8, 13, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44540, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44540, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44540, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44540, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44540, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44540, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_44540_valid : ∀ k ∈ group7Mask44540, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44540 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 29347. -/
noncomputable def v29347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 0 ⟨7, 44540, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29348. -/
noncomputable def v29348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 1 ⟨7, 44540, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29349. -/
noncomputable def v29349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 2 ⟨7, 44540, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29350. -/
noncomputable def v29350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 3 ⟨7, 44540, 2, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29351. -/
noncomputable def v29351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 4 ⟨7, 44540, 2, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29352. -/
noncomputable def v29352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 5 ⟨7, 44540, 2, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29353. -/
noncomputable def v29353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 6 ⟨7, 44540, 2, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29354. -/
noncomputable def v29354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 7 ⟨7, 44540, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29355. -/
noncomputable def v29355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 8 ⟨7, 44540, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29356. -/
noncomputable def v29356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 9 ⟨7, 44540, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29357. -/
noncomputable def v29357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 10 ⟨7, 44540, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29358. -/
noncomputable def v29358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 11 ⟨7, 44540, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29359. -/
noncomputable def v29359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 12 ⟨7, 44540, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29360. -/
noncomputable def v29360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 13 ⟨7, 44540, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29361. -/
noncomputable def v29361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 14 ⟨7, 44540, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29362. -/
noncomputable def v29362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 15 ⟨7, 44540, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29363. -/
noncomputable def v29363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 16 ⟨7, 44540, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29364. -/
noncomputable def v29364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 17 ⟨7, 44540, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29365. -/
noncomputable def v29365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 18 ⟨7, 44540, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29366. -/
noncomputable def v29366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 19 ⟨7, 44540, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29367. -/
noncomputable def v29367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 20 ⟨7, 44540, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29368. -/
noncomputable def v29368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 21 ⟨7, 44540, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29369. -/
noncomputable def v29369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 22 ⟨7, 44540, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29370. -/
noncomputable def v29370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 23 ⟨7, 44540, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29371. -/
noncomputable def v29371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 24 ⟨7, 44540, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29372. -/
noncomputable def v29372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 25 ⟨7, 44540, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29373. -/
noncomputable def v29373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 26 ⟨7, 44540, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29374. -/
noncomputable def v29374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 27 ⟨7, 44540, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29375. -/
noncomputable def v29375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 28 ⟨7, 44540, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29376. -/
noncomputable def v29376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 29 ⟨7, 44540, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29377. -/
noncomputable def v29377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 30 ⟨7, 44540, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29378. -/
noncomputable def v29378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 31 ⟨7, 44540, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29379. -/
noncomputable def v29379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 32 ⟨7, 44540, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29380. -/
noncomputable def v29380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 33 ⟨7, 44540, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29381. -/
noncomputable def v29381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 34 ⟨7, 44540, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29382. -/
noncomputable def v29382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 35 ⟨7, 44540, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29383. -/
noncomputable def v29383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 36 ⟨7, 44540, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29384. -/
noncomputable def v29384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 37 ⟨7, 44540, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29385. -/
noncomputable def v29385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 38 ⟨7, 44540, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29386. -/
noncomputable def v29386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 39 ⟨7, 44540, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29387. -/
noncomputable def v29387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 40 ⟨7, 44540, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29388. -/
noncomputable def v29388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 41 ⟨7, 44540, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29389. -/
noncomputable def v29389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 42 ⟨7, 44540, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29390. -/
noncomputable def v29390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 43 ⟨7, 44540, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29391. -/
noncomputable def v29391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 44 ⟨7, 44540, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29392. -/
noncomputable def v29392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 45 ⟨7, 44540, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29393. -/
noncomputable def v29393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 46 ⟨7, 44540, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29394. -/
noncomputable def v29394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 47 ⟨7, 44540, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29395. -/
noncomputable def v29395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 48 ⟨7, 44540, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29396. -/
noncomputable def v29396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 49 ⟨7, 44540, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29397. -/
noncomputable def v29397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 50 ⟨7, 44540, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29398. -/
noncomputable def v29398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 51 ⟨7, 44540, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29399. -/
noncomputable def v29399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 52 ⟨7, 44540, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29400. -/
noncomputable def v29400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 53 ⟨7, 44540, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29401. -/
noncomputable def v29401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 54 ⟨7, 44540, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29402. -/
noncomputable def v29402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 55 ⟨7, 44540, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29403. -/
noncomputable def v29403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 56 ⟨7, 44540, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29404. -/
noncomputable def v29404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 57 ⟨7, 44540, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29405. -/
noncomputable def v29405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 58 ⟨7, 44540, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29406. -/
noncomputable def v29406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 59 ⟨7, 44540, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29407. -/
noncomputable def v29407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 60 ⟨7, 44540, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29408. -/
noncomputable def v29408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 61 ⟨7, 44540, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29409. -/
noncomputable def v29409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 62 ⟨7, 44540, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29410. -/
noncomputable def v29410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 63 ⟨7, 44540, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29411. -/
noncomputable def v29411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 64 ⟨7, 44540, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29412. -/
noncomputable def v29412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44540 group7_44540_valid 65 ⟨7, 44540, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44541. -/
noncomputable def group7Mask44541 : List PatternKey := [⟨7, 44541, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44541, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44541, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541,
    0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 0, 8, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 0, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44541, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44541, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44541, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44541, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541,
    2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 2, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 2, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44541, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 3, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44541, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44541, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541,
    3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 4, 4,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 4, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44541, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44541, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 4, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44541, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44541, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541,
    5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 5, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 5, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 6, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 44541, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 6, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44541, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44541, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44541, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541,
    7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 7, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 8, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44541, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44541, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 8, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44541, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 44541, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44541, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44541, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44541, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_44541_valid : ∀ k ∈ group7Mask44541, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44541 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 29413. -/
noncomputable def v29413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 0 ⟨7, 44541, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29414. -/
noncomputable def v29414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 1 ⟨7, 44541, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29415. -/
noncomputable def v29415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 2 ⟨7, 44541, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29416. -/
noncomputable def v29416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 3 ⟨7, 44541, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29417. -/
noncomputable def v29417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 4 ⟨7, 44541, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29418. -/
noncomputable def v29418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 5 ⟨7, 44541, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29419. -/
noncomputable def v29419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 6 ⟨7, 44541, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29420. -/
noncomputable def v29420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 7 ⟨7, 44541, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29421. -/
noncomputable def v29421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 8 ⟨7, 44541, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29422. -/
noncomputable def v29422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 9 ⟨7, 44541, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29423. -/
noncomputable def v29423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 10 ⟨7, 44541, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29424. -/
noncomputable def v29424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 11 ⟨7, 44541, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29425. -/
noncomputable def v29425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 12 ⟨7, 44541, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29426. -/
noncomputable def v29426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 13 ⟨7, 44541, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29427. -/
noncomputable def v29427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 14 ⟨7, 44541, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29428. -/
noncomputable def v29428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 15 ⟨7, 44541, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29429. -/
noncomputable def v29429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 16 ⟨7, 44541, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29430. -/
noncomputable def v29430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 17 ⟨7, 44541, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29431. -/
noncomputable def v29431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 18 ⟨7, 44541, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29432. -/
noncomputable def v29432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 19 ⟨7, 44541, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29433. -/
noncomputable def v29433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 20 ⟨7, 44541, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29434. -/
noncomputable def v29434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 21 ⟨7, 44541, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29435. -/
noncomputable def v29435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 22 ⟨7, 44541, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29436. -/
noncomputable def v29436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 23 ⟨7, 44541, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29437. -/
noncomputable def v29437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 24 ⟨7, 44541, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29438. -/
noncomputable def v29438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 25 ⟨7, 44541, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29439. -/
noncomputable def v29439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 26 ⟨7, 44541, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29440. -/
noncomputable def v29440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 27 ⟨7, 44541, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29441. -/
noncomputable def v29441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 28 ⟨7, 44541, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29442. -/
noncomputable def v29442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 29 ⟨7, 44541, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29443. -/
noncomputable def v29443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 30 ⟨7, 44541, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29444. -/
noncomputable def v29444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 31 ⟨7, 44541, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29445. -/
noncomputable def v29445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 32 ⟨7, 44541, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29446. -/
noncomputable def v29446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 33 ⟨7, 44541, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29447. -/
noncomputable def v29447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 34 ⟨7, 44541, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29448. -/
noncomputable def v29448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 35 ⟨7, 44541, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29449. -/
noncomputable def v29449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 36 ⟨7, 44541, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29450. -/
noncomputable def v29450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 37 ⟨7, 44541, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29451. -/
noncomputable def v29451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 38 ⟨7, 44541, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29452. -/
noncomputable def v29452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 39 ⟨7, 44541, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29453. -/
noncomputable def v29453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 40 ⟨7, 44541, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29454. -/
noncomputable def v29454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 41 ⟨7, 44541, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29455. -/
noncomputable def v29455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 42 ⟨7, 44541, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29456. -/
noncomputable def v29456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 43 ⟨7, 44541, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29457. -/
noncomputable def v29457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 44 ⟨7, 44541, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29458. -/
noncomputable def v29458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 45 ⟨7, 44541, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29459. -/
noncomputable def v29459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 46 ⟨7, 44541, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29460. -/
noncomputable def v29460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 47 ⟨7, 44541, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29461. -/
noncomputable def v29461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 48 ⟨7, 44541, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29462. -/
noncomputable def v29462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 49 ⟨7, 44541, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29463. -/
noncomputable def v29463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 50 ⟨7, 44541, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29464. -/
noncomputable def v29464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 51 ⟨7, 44541, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29465. -/
noncomputable def v29465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 52 ⟨7, 44541, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29466. -/
noncomputable def v29466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 53 ⟨7, 44541, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29467. -/
noncomputable def v29467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 54 ⟨7, 44541, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29468. -/
noncomputable def v29468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 55 ⟨7, 44541, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29469. -/
noncomputable def v29469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 56 ⟨7, 44541, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29470. -/
noncomputable def v29470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 57 ⟨7, 44541, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29471. -/
noncomputable def v29471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 58 ⟨7, 44541, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29472. -/
noncomputable def v29472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 59 ⟨7, 44541, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29473. -/
noncomputable def v29473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 60 ⟨7, 44541, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29474. -/
noncomputable def v29474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 61 ⟨7, 44541, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29475. -/
noncomputable def v29475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 62 ⟨7, 44541, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29476. -/
noncomputable def v29476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 63 ⟨7, 44541, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29477. -/
noncomputable def v29477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 64 ⟨7, 44541, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29478. -/
noncomputable def v29478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 65 ⟨7, 44541, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29479. -/
noncomputable def v29479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 66 ⟨7, 44541, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29480. -/
noncomputable def v29480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 67 ⟨7, 44541, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29481. -/
noncomputable def v29481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 68 ⟨7, 44541, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29482. -/
noncomputable def v29482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 69 ⟨7, 44541, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29483. -/
noncomputable def v29483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 70 ⟨7, 44541, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29484. -/
noncomputable def v29484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 71 ⟨7, 44541, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29485. -/
noncomputable def v29485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 72 ⟨7, 44541, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29486. -/
noncomputable def v29486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 73 ⟨7, 44541, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29487. -/
noncomputable def v29487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 74 ⟨7, 44541, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29488. -/
noncomputable def v29488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 75 ⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29489. -/
noncomputable def v29489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 76 ⟨7, 44541, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29490. -/
noncomputable def v29490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44541 group7_44541_valid 77 ⟨7, 44541, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44542. -/
noncomputable def group7Mask44542 : List PatternKey := [⟨7, 44542, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44542, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44542, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542,
    1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 1, 8, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 1, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44542, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44542, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44542, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44542, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542,
    2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 2, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 2, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44542, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 3, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44542, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44542, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542,
    3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 4, 4,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 4, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44542, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44542, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 4, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44542, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542,
    5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 5, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 5, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 6, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 44542, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 6, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44542, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44542, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44542, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542,
    7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 7, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 8, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44542, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44542, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 8, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44542, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 44542, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44542, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44542, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44542, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_44542_valid : ∀ k ∈ group7Mask44542, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44542 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 29491. -/
noncomputable def v29491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 0 ⟨7, 44542, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29492. -/
noncomputable def v29492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 1 ⟨7, 44542, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29493. -/
noncomputable def v29493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 2 ⟨7, 44542, 1, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29494. -/
noncomputable def v29494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 3 ⟨7, 44542, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29495. -/
noncomputable def v29495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 4 ⟨7, 44542, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29496. -/
noncomputable def v29496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 5 ⟨7, 44542, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29497. -/
noncomputable def v29497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 6 ⟨7, 44542, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29498. -/
noncomputable def v29498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 7 ⟨7, 44542, 1, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29499. -/
noncomputable def v29499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 8 ⟨7, 44542, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29500. -/
noncomputable def v29500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 9 ⟨7, 44542, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29501. -/
noncomputable def v29501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 10 ⟨7, 44542, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29502. -/
noncomputable def v29502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 11 ⟨7, 44542, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29503. -/
noncomputable def v29503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 12 ⟨7, 44542, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29504. -/
noncomputable def v29504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 13 ⟨7, 44542, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29505. -/
noncomputable def v29505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 14 ⟨7, 44542, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29506. -/
noncomputable def v29506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 15 ⟨7, 44542, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29507. -/
noncomputable def v29507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 16 ⟨7, 44542, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29508. -/
noncomputable def v29508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 17 ⟨7, 44542, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29509. -/
noncomputable def v29509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 18 ⟨7, 44542, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29510. -/
noncomputable def v29510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 19 ⟨7, 44542, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29511. -/
noncomputable def v29511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 20 ⟨7, 44542, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29512. -/
noncomputable def v29512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 21 ⟨7, 44542, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29513. -/
noncomputable def v29513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 22 ⟨7, 44542, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29514. -/
noncomputable def v29514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 23 ⟨7, 44542, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29515. -/
noncomputable def v29515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 24 ⟨7, 44542, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29516. -/
noncomputable def v29516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 25 ⟨7, 44542, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29517. -/
noncomputable def v29517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 26 ⟨7, 44542, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29518. -/
noncomputable def v29518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 27 ⟨7, 44542, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29519. -/
noncomputable def v29519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 28 ⟨7, 44542, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29520. -/
noncomputable def v29520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 29 ⟨7, 44542, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29521. -/
noncomputable def v29521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 30 ⟨7, 44542, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29522. -/
noncomputable def v29522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 31 ⟨7, 44542, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29523. -/
noncomputable def v29523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 32 ⟨7, 44542, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29524. -/
noncomputable def v29524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 33 ⟨7, 44542, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29525. -/
noncomputable def v29525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 34 ⟨7, 44542, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29526. -/
noncomputable def v29526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 35 ⟨7, 44542, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29527. -/
noncomputable def v29527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 36 ⟨7, 44542, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29528. -/
noncomputable def v29528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 37 ⟨7, 44542, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29529. -/
noncomputable def v29529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 38 ⟨7, 44542, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29530. -/
noncomputable def v29530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 39 ⟨7, 44542, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29531. -/
noncomputable def v29531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 40 ⟨7, 44542, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29532. -/
noncomputable def v29532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 41 ⟨7, 44542, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29533. -/
noncomputable def v29533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 42 ⟨7, 44542, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29534. -/
noncomputable def v29534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 43 ⟨7, 44542, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29535. -/
noncomputable def v29535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 44 ⟨7, 44542, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29536. -/
noncomputable def v29536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 45 ⟨7, 44542, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29537. -/
noncomputable def v29537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 46 ⟨7, 44542, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29538. -/
noncomputable def v29538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 47 ⟨7, 44542, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29539. -/
noncomputable def v29539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 48 ⟨7, 44542, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29540. -/
noncomputable def v29540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 49 ⟨7, 44542, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29541. -/
noncomputable def v29541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 50 ⟨7, 44542, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29542. -/
noncomputable def v29542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 51 ⟨7, 44542, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29543. -/
noncomputable def v29543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 52 ⟨7, 44542, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29544. -/
noncomputable def v29544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 53 ⟨7, 44542, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29545. -/
noncomputable def v29545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 54 ⟨7, 44542, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29546. -/
noncomputable def v29546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 55 ⟨7, 44542, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29547. -/
noncomputable def v29547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 56 ⟨7, 44542, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29548. -/
noncomputable def v29548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 57 ⟨7, 44542, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29549. -/
noncomputable def v29549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 58 ⟨7, 44542, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29550. -/
noncomputable def v29550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 59 ⟨7, 44542, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29551. -/
noncomputable def v29551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 60 ⟨7, 44542, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29552. -/
noncomputable def v29552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 61 ⟨7, 44542, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29553. -/
noncomputable def v29553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 62 ⟨7, 44542, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29554. -/
noncomputable def v29554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 63 ⟨7, 44542, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29555. -/
noncomputable def v29555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 64 ⟨7, 44542, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29556. -/
noncomputable def v29556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 65 ⟨7, 44542, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29557. -/
noncomputable def v29557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 66 ⟨7, 44542, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29558. -/
noncomputable def v29558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 67 ⟨7, 44542, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29559. -/
noncomputable def v29559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 68 ⟨7, 44542, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29560. -/
noncomputable def v29560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 69 ⟨7, 44542, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29561. -/
noncomputable def v29561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 70 ⟨7, 44542, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29562. -/
noncomputable def v29562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 71 ⟨7, 44542, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29563. -/
noncomputable def v29563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 72 ⟨7, 44542, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29564. -/
noncomputable def v29564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 73 ⟨7, 44542, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29565. -/
noncomputable def v29565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 74 ⟨7, 44542, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29566. -/
noncomputable def v29566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 75 ⟨7, 44542, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29567. -/
noncomputable def v29567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 76 ⟨7, 44542, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29568. -/
noncomputable def v29568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44542 group7_44542_valid 77 ⟨7, 44542, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44543. -/
noncomputable def group7Mask44543 : List PatternKey := [⟨7, 44543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44543, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44543, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543,
    0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 0, 7, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 0, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44543, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44543, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 1, 1, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 44543, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44543, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543,
    1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 1, 8, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 1, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44543, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44543, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44543, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44543, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543,
    2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 2, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 2, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44543, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 3, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44543, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44543, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543,
    3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 4, 4,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 4, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44543, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44543, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 4, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44543, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543,
    5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 5, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 5, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 6, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 44543, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 6, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44543, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44543, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44543, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543,
    7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 7, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 8, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44543, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44543, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 8, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44543, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 44543, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44543, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44543, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44543, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_44543_valid : ∀ k ∈ group7Mask44543, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44543 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 29569. -/
noncomputable def v29569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 0 ⟨7, 44543, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29570. -/
noncomputable def v29570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 1 ⟨7, 44543, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29571. -/
noncomputable def v29571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 2 ⟨7, 44543, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29572. -/
noncomputable def v29572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 3 ⟨7, 44543, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29573. -/
noncomputable def v29573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 4 ⟨7, 44543, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29574. -/
noncomputable def v29574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 5 ⟨7, 44543, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29575. -/
noncomputable def v29575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 6 ⟨7, 44543, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29576. -/
noncomputable def v29576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 7 ⟨7, 44543, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29577. -/
noncomputable def v29577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 8 ⟨7, 44543, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29578. -/
noncomputable def v29578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 9 ⟨7, 44543, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29579. -/
noncomputable def v29579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 10 ⟨7, 44543, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29580. -/
noncomputable def v29580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 11 ⟨7, 44543, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29581. -/
noncomputable def v29581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 12 ⟨7, 44543, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29582. -/
noncomputable def v29582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 13 ⟨7, 44543, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29583. -/
noncomputable def v29583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 14 ⟨7, 44543, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29584. -/
noncomputable def v29584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 15 ⟨7, 44543, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29585. -/
noncomputable def v29585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 16 ⟨7, 44543, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29586. -/
noncomputable def v29586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 17 ⟨7, 44543, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29587. -/
noncomputable def v29587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 18 ⟨7, 44543, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29588. -/
noncomputable def v29588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 19 ⟨7, 44543, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29589. -/
noncomputable def v29589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 20 ⟨7, 44543, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29590. -/
noncomputable def v29590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 21 ⟨7, 44543, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29591. -/
noncomputable def v29591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 22 ⟨7, 44543, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29592. -/
noncomputable def v29592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 23 ⟨7, 44543, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29593. -/
noncomputable def v29593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 24 ⟨7, 44543, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29594. -/
noncomputable def v29594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 25 ⟨7, 44543, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29595. -/
noncomputable def v29595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 26 ⟨7, 44543, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29596. -/
noncomputable def v29596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 27 ⟨7, 44543, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29597. -/
noncomputable def v29597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 28 ⟨7, 44543, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29598. -/
noncomputable def v29598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 29 ⟨7, 44543, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29599. -/
noncomputable def v29599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 30 ⟨7, 44543, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29600. -/
noncomputable def v29600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 31 ⟨7, 44543, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29601. -/
noncomputable def v29601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 32 ⟨7, 44543, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29602. -/
noncomputable def v29602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 33 ⟨7, 44543, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29603. -/
noncomputable def v29603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 34 ⟨7, 44543, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29604. -/
noncomputable def v29604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 35 ⟨7, 44543, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29605. -/
noncomputable def v29605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 36 ⟨7, 44543, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29606. -/
noncomputable def v29606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 37 ⟨7, 44543, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29607. -/
noncomputable def v29607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 38 ⟨7, 44543, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29608. -/
noncomputable def v29608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 39 ⟨7, 44543, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29609. -/
noncomputable def v29609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 40 ⟨7, 44543, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29610. -/
noncomputable def v29610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 41 ⟨7, 44543, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29611. -/
noncomputable def v29611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 42 ⟨7, 44543, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29612. -/
noncomputable def v29612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 43 ⟨7, 44543, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29613. -/
noncomputable def v29613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 44 ⟨7, 44543, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29614. -/
noncomputable def v29614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 45 ⟨7, 44543, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29615. -/
noncomputable def v29615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 46 ⟨7, 44543, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29616. -/
noncomputable def v29616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 47 ⟨7, 44543, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29617. -/
noncomputable def v29617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 48 ⟨7, 44543, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29618. -/
noncomputable def v29618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 49 ⟨7, 44543, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29619. -/
noncomputable def v29619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 50 ⟨7, 44543, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29620. -/
noncomputable def v29620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 51 ⟨7, 44543, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29621. -/
noncomputable def v29621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 52 ⟨7, 44543, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29622. -/
noncomputable def v29622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 53 ⟨7, 44543, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29623. -/
noncomputable def v29623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 54 ⟨7, 44543, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29624. -/
noncomputable def v29624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 55 ⟨7, 44543, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29625. -/
noncomputable def v29625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 56 ⟨7, 44543, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29626. -/
noncomputable def v29626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 57 ⟨7, 44543, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29627. -/
noncomputable def v29627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 58 ⟨7, 44543, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29628. -/
noncomputable def v29628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 59 ⟨7, 44543, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29629. -/
noncomputable def v29629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 60 ⟨7, 44543, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29630. -/
noncomputable def v29630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 61 ⟨7, 44543, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29631. -/
noncomputable def v29631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 62 ⟨7, 44543, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29632. -/
noncomputable def v29632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 63 ⟨7, 44543, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29633. -/
noncomputable def v29633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 64 ⟨7, 44543, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29634. -/
noncomputable def v29634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 65 ⟨7, 44543, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29635. -/
noncomputable def v29635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 66 ⟨7, 44543, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29636. -/
noncomputable def v29636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 67 ⟨7, 44543, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29637. -/
noncomputable def v29637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 68 ⟨7, 44543, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29638. -/
noncomputable def v29638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 69 ⟨7, 44543, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29639. -/
noncomputable def v29639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 70 ⟨7, 44543, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29640. -/
noncomputable def v29640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 71 ⟨7, 44543, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29641. -/
noncomputable def v29641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 72 ⟨7, 44543, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29642. -/
noncomputable def v29642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 73 ⟨7, 44543, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29643. -/
noncomputable def v29643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 74 ⟨7, 44543, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29644. -/
noncomputable def v29644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 75 ⟨7, 44543, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29645. -/
noncomputable def v29645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 76 ⟨7, 44543, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29646. -/
noncomputable def v29646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 77 ⟨7, 44543, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29647. -/
noncomputable def v29647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 78 ⟨7, 44543, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29648. -/
noncomputable def v29648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 79 ⟨7, 44543, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29649. -/
noncomputable def v29649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 80 ⟨7, 44543, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29650. -/
noncomputable def v29650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 81 ⟨7, 44543, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29651. -/
noncomputable def v29651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 82 ⟨7, 44543, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29652. -/
noncomputable def v29652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 83 ⟨7, 44543, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29653. -/
noncomputable def v29653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 84 ⟨7, 44543, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29654. -/
noncomputable def v29654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 85 ⟨7, 44543, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29655. -/
noncomputable def v29655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 86 ⟨7, 44543, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29656. -/
noncomputable def v29656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 87 ⟨7, 44543, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29657. -/
noncomputable def v29657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 88 ⟨7, 44543, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29658. -/
noncomputable def v29658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 89 ⟨7, 44543, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29659. -/
noncomputable def v29659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44543 group7_44543_valid 90 ⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44856. -/
noncomputable def group7Mask44856 : List PatternKey := [⟨7, 44856, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44856, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44856, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44856, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44856, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44856,
    3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44856, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44856, 3, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44856, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44856, 5, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44856, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44856, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44856, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44856, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44856, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44856, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 44856, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_44856_valid : ∀ k ∈ group7Mask44856, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44856 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 29660. -/
noncomputable def v29660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44856 group7_44856_valid 0 ⟨7, 44856, 3, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29661. -/
noncomputable def v29661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44856 group7_44856_valid 1 ⟨7, 44856, 3, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29662. -/
noncomputable def v29662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44856 group7_44856_valid 2 ⟨7, 44856, 3, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29663. -/
noncomputable def v29663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44856 group7_44856_valid 3 ⟨7, 44856, 3, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29664. -/
noncomputable def v29664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44856 group7_44856_valid 4 ⟨7, 44856, 3, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29665. -/
noncomputable def v29665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44856 group7_44856_valid 5 ⟨7, 44856, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29666. -/
noncomputable def v29666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44856 group7_44856_valid 6 ⟨7, 44856, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29667. -/
noncomputable def v29667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44856 group7_44856_valid 7 ⟨7, 44856, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29668. -/
noncomputable def v29668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44856 group7_44856_valid 8 ⟨7, 44856, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29669. -/
noncomputable def v29669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44856 group7_44856_valid 9 ⟨7, 44856, 5, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29670. -/
noncomputable def v29670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44856 group7_44856_valid 10 ⟨7, 44856, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29671. -/
noncomputable def v29671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44856 group7_44856_valid 11 ⟨7, 44856, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29672. -/
noncomputable def v29672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44856 group7_44856_valid 12 ⟨7, 44856, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29673. -/
noncomputable def v29673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44856 group7_44856_valid 13 ⟨7, 44856, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29674. -/
noncomputable def v29674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44856 group7_44856_valid 14 ⟨7, 44856, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29675. -/
noncomputable def v29675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44856 group7_44856_valid 15 ⟨7, 44856, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29676. -/
noncomputable def v29676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44856 group7_44856_valid 16 ⟨7, 44856, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44857. -/
noncomputable def group7Mask44857 : List PatternKey := [⟨7, 44857, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44857, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44857, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44857, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44857, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44857,
    3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44857, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44857, 3, 5, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44857, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44857, 3, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 44857, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44857, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44857, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44857, 3, 15, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44857, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44857, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44857, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44857, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44857,
    11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44857, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44857, 13,
    13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44857, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_44857_valid : ∀ k ∈ group7Mask44857, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44857 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 29677. -/
noncomputable def v29677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44857 group7_44857_valid 0 ⟨7, 44857, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29678. -/
noncomputable def v29678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44857 group7_44857_valid 1 ⟨7, 44857, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29679. -/
noncomputable def v29679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44857 group7_44857_valid 2 ⟨7, 44857, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29680. -/
noncomputable def v29680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44857 group7_44857_valid 3 ⟨7, 44857, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29681. -/
noncomputable def v29681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44857 group7_44857_valid 4 ⟨7, 44857, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29682. -/
noncomputable def v29682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44857 group7_44857_valid 5 ⟨7, 44857, 3, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29683. -/
noncomputable def v29683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44857 group7_44857_valid 6 ⟨7, 44857, 3, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29684. -/
noncomputable def v29684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44857 group7_44857_valid 7 ⟨7, 44857, 3, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29685. -/
noncomputable def v29685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44857 group7_44857_valid 8 ⟨7, 44857, 3, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29686. -/
noncomputable def v29686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44857 group7_44857_valid 9 ⟨7, 44857, 3, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29687. -/
noncomputable def v29687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44857 group7_44857_valid 10 ⟨7, 44857, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29688. -/
noncomputable def v29688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44857 group7_44857_valid 11 ⟨7, 44857, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29689. -/
noncomputable def v29689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44857 group7_44857_valid 12 ⟨7, 44857, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29690. -/
noncomputable def v29690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44857 group7_44857_valid 13 ⟨7, 44857, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29691. -/
noncomputable def v29691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44857 group7_44857_valid 14 ⟨7, 44857, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29692. -/
noncomputable def v29692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44857 group7_44857_valid 15 ⟨7, 44857, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29693. -/
noncomputable def v29693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44857 group7_44857_valid 16 ⟨7, 44857, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29694. -/
noncomputable def v29694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44857 group7_44857_valid 17 ⟨7, 44857, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29695. -/
noncomputable def v29695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44857 group7_44857_valid 18 ⟨7, 44857, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29696. -/
noncomputable def v29696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44857 group7_44857_valid 19 ⟨7, 44857, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29697. -/
noncomputable def v29697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44857 group7_44857_valid 20 ⟨7, 44857, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29698. -/
noncomputable def v29698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44857 group7_44857_valid 21 ⟨7, 44857, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44858. -/
noncomputable def group7Mask44858 : List PatternKey := [⟨7, 44858, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44858, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44858, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858,
    1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 1, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 1, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44858, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 3, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44858, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44858, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858,
    3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 4, 5,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 4, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44858, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44858, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 4, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44858, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44858, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858,
    5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 5, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 8, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44858, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44858, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 8, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44858, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44858, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44858, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44858, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44858, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44858, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44858, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44858, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_44858_valid : ∀ k ∈ group7Mask44858, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44858 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 29699. -/
noncomputable def v29699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 0 ⟨7, 44858, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29700. -/
noncomputable def v29700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 1 ⟨7, 44858, 1, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29701. -/
noncomputable def v29701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 2 ⟨7, 44858, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29702. -/
noncomputable def v29702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 3 ⟨7, 44858, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29703. -/
noncomputable def v29703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 4 ⟨7, 44858, 1, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29704. -/
noncomputable def v29704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 5 ⟨7, 44858, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29705. -/
noncomputable def v29705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 6 ⟨7, 44858, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29706. -/
noncomputable def v29706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 7 ⟨7, 44858, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29707. -/
noncomputable def v29707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 8 ⟨7, 44858, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29708. -/
noncomputable def v29708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 9 ⟨7, 44858, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29709. -/
noncomputable def v29709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 10 ⟨7, 44858, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29710. -/
noncomputable def v29710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 11 ⟨7, 44858, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29711. -/
noncomputable def v29711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 12 ⟨7, 44858, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29712. -/
noncomputable def v29712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 13 ⟨7, 44858, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29713. -/
noncomputable def v29713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 14 ⟨7, 44858, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29714. -/
noncomputable def v29714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 15 ⟨7, 44858, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29715. -/
noncomputable def v29715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 16 ⟨7, 44858, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29716. -/
noncomputable def v29716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 17 ⟨7, 44858, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29717. -/
noncomputable def v29717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 18 ⟨7, 44858, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29718. -/
noncomputable def v29718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 19 ⟨7, 44858, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29719. -/
noncomputable def v29719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 20 ⟨7, 44858, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29720. -/
noncomputable def v29720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 21 ⟨7, 44858, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29721. -/
noncomputable def v29721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 22 ⟨7, 44858, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29722. -/
noncomputable def v29722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 23 ⟨7, 44858, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29723. -/
noncomputable def v29723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 24 ⟨7, 44858, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29724. -/
noncomputable def v29724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 25 ⟨7, 44858, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29725. -/
noncomputable def v29725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 26 ⟨7, 44858, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29726. -/
noncomputable def v29726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 27 ⟨7, 44858, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29727. -/
noncomputable def v29727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 28 ⟨7, 44858, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29728. -/
noncomputable def v29728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 29 ⟨7, 44858, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29729. -/
noncomputable def v29729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 30 ⟨7, 44858, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29730. -/
noncomputable def v29730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 31 ⟨7, 44858, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29731. -/
noncomputable def v29731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 32 ⟨7, 44858, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29732. -/
noncomputable def v29732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 33 ⟨7, 44858, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29733. -/
noncomputable def v29733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 34 ⟨7, 44858, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29734. -/
noncomputable def v29734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 35 ⟨7, 44858, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29735. -/
noncomputable def v29735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 36 ⟨7, 44858, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29736. -/
noncomputable def v29736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 37 ⟨7, 44858, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29737. -/
noncomputable def v29737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 38 ⟨7, 44858, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29738. -/
noncomputable def v29738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 39 ⟨7, 44858, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29739. -/
noncomputable def v29739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 40 ⟨7, 44858, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29740. -/
noncomputable def v29740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 41 ⟨7, 44858, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29741. -/
noncomputable def v29741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 42 ⟨7, 44858, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29742. -/
noncomputable def v29742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 43 ⟨7, 44858, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29743. -/
noncomputable def v29743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 44 ⟨7, 44858, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29744. -/
noncomputable def v29744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 45 ⟨7, 44858, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29745. -/
noncomputable def v29745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 46 ⟨7, 44858, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29746. -/
noncomputable def v29746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 47 ⟨7, 44858, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29747. -/
noncomputable def v29747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 48 ⟨7, 44858, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29748. -/
noncomputable def v29748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 49 ⟨7, 44858, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29749. -/
noncomputable def v29749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 50 ⟨7, 44858, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29750. -/
noncomputable def v29750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 51 ⟨7, 44858, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29751. -/
noncomputable def v29751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 52 ⟨7, 44858, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29752. -/
noncomputable def v29752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 53 ⟨7, 44858, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29753. -/
noncomputable def v29753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44858 group7_44858_valid 54 ⟨7, 44858, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44859. -/
noncomputable def group7Mask44859 : List PatternKey := [⟨7, 44859, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44859, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44859, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859,
    0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 0, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 0, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 1, 1, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 44859, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44859, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44859, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859,
    1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 1, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 3, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44859, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44859, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 44859, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44859, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859,
    4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 4, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 4, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44859, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44859, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 5, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44859, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44859, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859,
    5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 8, 9,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 8, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 8, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 44859, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44859, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 9, 13, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44859, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44859, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44859, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44859, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44859, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44859, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_44859_valid : ∀ k ∈ group7Mask44859, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44859 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 29754. -/
noncomputable def v29754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 0 ⟨7, 44859, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29755. -/
noncomputable def v29755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 1 ⟨7, 44859, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29756. -/
noncomputable def v29756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 2 ⟨7, 44859, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29757. -/
noncomputable def v29757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 3 ⟨7, 44859, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29758. -/
noncomputable def v29758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 4 ⟨7, 44859, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29759. -/
noncomputable def v29759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 5 ⟨7, 44859, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29760. -/
noncomputable def v29760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 6 ⟨7, 44859, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29761. -/
noncomputable def v29761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 7 ⟨7, 44859, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29762. -/
noncomputable def v29762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 8 ⟨7, 44859, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29763. -/
noncomputable def v29763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 9 ⟨7, 44859, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29764. -/
noncomputable def v29764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 10 ⟨7, 44859, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29765. -/
noncomputable def v29765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 11 ⟨7, 44859, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29766. -/
noncomputable def v29766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 12 ⟨7, 44859, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29767. -/
noncomputable def v29767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 13 ⟨7, 44859, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29768. -/
noncomputable def v29768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 14 ⟨7, 44859, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29769. -/
noncomputable def v29769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 15 ⟨7, 44859, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29770. -/
noncomputable def v29770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 16 ⟨7, 44859, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29771. -/
noncomputable def v29771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 17 ⟨7, 44859, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29772. -/
noncomputable def v29772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 18 ⟨7, 44859, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29773. -/
noncomputable def v29773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 19 ⟨7, 44859, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29774. -/
noncomputable def v29774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 20 ⟨7, 44859, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29775. -/
noncomputable def v29775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 21 ⟨7, 44859, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29776. -/
noncomputable def v29776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 22 ⟨7, 44859, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29777. -/
noncomputable def v29777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 23 ⟨7, 44859, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29778. -/
noncomputable def v29778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 24 ⟨7, 44859, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29779. -/
noncomputable def v29779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 25 ⟨7, 44859, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29780. -/
noncomputable def v29780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 26 ⟨7, 44859, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29781. -/
noncomputable def v29781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 27 ⟨7, 44859, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29782. -/
noncomputable def v29782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 28 ⟨7, 44859, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29783. -/
noncomputable def v29783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 29 ⟨7, 44859, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29784. -/
noncomputable def v29784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 30 ⟨7, 44859, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29785. -/
noncomputable def v29785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 31 ⟨7, 44859, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29786. -/
noncomputable def v29786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 32 ⟨7, 44859, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29787. -/
noncomputable def v29787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 33 ⟨7, 44859, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29788. -/
noncomputable def v29788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 34 ⟨7, 44859, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29789. -/
noncomputable def v29789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 35 ⟨7, 44859, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29790. -/
noncomputable def v29790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 36 ⟨7, 44859, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29791. -/
noncomputable def v29791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 37 ⟨7, 44859, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29792. -/
noncomputable def v29792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 38 ⟨7, 44859, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29793. -/
noncomputable def v29793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 39 ⟨7, 44859, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29794. -/
noncomputable def v29794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 40 ⟨7, 44859, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29795. -/
noncomputable def v29795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 41 ⟨7, 44859, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29796. -/
noncomputable def v29796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 42 ⟨7, 44859, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29797. -/
noncomputable def v29797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 43 ⟨7, 44859, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29798. -/
noncomputable def v29798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 44 ⟨7, 44859, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29799. -/
noncomputable def v29799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 45 ⟨7, 44859, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29800. -/
noncomputable def v29800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 46 ⟨7, 44859, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29801. -/
noncomputable def v29801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 47 ⟨7, 44859, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29802. -/
noncomputable def v29802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 48 ⟨7, 44859, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29803. -/
noncomputable def v29803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 49 ⟨7, 44859, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29804. -/
noncomputable def v29804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 50 ⟨7, 44859, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29805. -/
noncomputable def v29805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 51 ⟨7, 44859, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29806. -/
noncomputable def v29806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 52 ⟨7, 44859, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29807. -/
noncomputable def v29807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 53 ⟨7, 44859, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29808. -/
noncomputable def v29808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 54 ⟨7, 44859, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29809. -/
noncomputable def v29809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 55 ⟨7, 44859, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29810. -/
noncomputable def v29810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 56 ⟨7, 44859, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29811. -/
noncomputable def v29811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 57 ⟨7, 44859, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29812. -/
noncomputable def v29812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 58 ⟨7, 44859, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29813. -/
noncomputable def v29813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 59 ⟨7, 44859, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29814. -/
noncomputable def v29814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 60 ⟨7, 44859, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29815. -/
noncomputable def v29815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 61 ⟨7, 44859, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29816. -/
noncomputable def v29816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 62 ⟨7, 44859, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29817. -/
noncomputable def v29817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 63 ⟨7, 44859, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29818. -/
noncomputable def v29818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 64 ⟨7, 44859, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29819. -/
noncomputable def v29819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44859 group7_44859_valid 65 ⟨7, 44859, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44862. -/
noncomputable def group7Mask44862 : List PatternKey := [⟨7, 44862, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44862, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44862, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862,
    1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 1, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 1, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 3, 3, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 44862, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 3, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44862, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44862, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862,
    3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 5, 5,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 5, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44862, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44862, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 8, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44862, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44862, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862,
    10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 10,
    13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 11, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 13, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩]
theorem group7_44862_valid : ∀ k ∈ group7Mask44862, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44862 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 29820. -/
noncomputable def v29820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 0 ⟨7, 44862, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29821. -/
noncomputable def v29821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 1 ⟨7, 44862, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29822. -/
noncomputable def v29822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 2 ⟨7, 44862, 1, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29823. -/
noncomputable def v29823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 3 ⟨7, 44862, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29824. -/
noncomputable def v29824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 4 ⟨7, 44862, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29825. -/
noncomputable def v29825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 5 ⟨7, 44862, 1, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29826. -/
noncomputable def v29826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 6 ⟨7, 44862, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29827. -/
noncomputable def v29827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 7 ⟨7, 44862, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29828. -/
noncomputable def v29828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 8 ⟨7, 44862, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29829. -/
noncomputable def v29829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 9 ⟨7, 44862, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29830. -/
noncomputable def v29830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 10 ⟨7, 44862, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29831. -/
noncomputable def v29831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 11 ⟨7, 44862, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29832. -/
noncomputable def v29832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 12 ⟨7, 44862, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29833. -/
noncomputable def v29833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 13 ⟨7, 44862, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29834. -/
noncomputable def v29834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 14 ⟨7, 44862, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29835. -/
noncomputable def v29835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 15 ⟨7, 44862, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29836. -/
noncomputable def v29836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 16 ⟨7, 44862, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29837. -/
noncomputable def v29837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 17 ⟨7, 44862, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29838. -/
noncomputable def v29838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 18 ⟨7, 44862, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29839. -/
noncomputable def v29839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 19 ⟨7, 44862, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29840. -/
noncomputable def v29840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 20 ⟨7, 44862, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29841. -/
noncomputable def v29841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 21 ⟨7, 44862, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29842. -/
noncomputable def v29842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 22 ⟨7, 44862, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29843. -/
noncomputable def v29843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 23 ⟨7, 44862, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29844. -/
noncomputable def v29844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 24 ⟨7, 44862, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29845. -/
noncomputable def v29845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 25 ⟨7, 44862, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29846. -/
noncomputable def v29846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 26 ⟨7, 44862, 8, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29847. -/
noncomputable def v29847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 27 ⟨7, 44862, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29848. -/
noncomputable def v29848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 28 ⟨7, 44862, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29849. -/
noncomputable def v29849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 29 ⟨7, 44862, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29850. -/
noncomputable def v29850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 30 ⟨7, 44862, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29851. -/
noncomputable def v29851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 31 ⟨7, 44862, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29852. -/
noncomputable def v29852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 32 ⟨7, 44862, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29853. -/
noncomputable def v29853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 33 ⟨7, 44862, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29854. -/
noncomputable def v29854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 34 ⟨7, 44862, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29855. -/
noncomputable def v29855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 35 ⟨7, 44862, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29856. -/
noncomputable def v29856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 36 ⟨7, 44862, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29857. -/
noncomputable def v29857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44862 group7_44862_valid 37 ⟨7, 44862, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
end EN.Certificate.SharedKeys
