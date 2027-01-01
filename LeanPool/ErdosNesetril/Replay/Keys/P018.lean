/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The verified pattern and serialization equality for canonical key entry 09178. -/
noncomputable def v09178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 0 ⟨6, 1789, 0, 0, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09179. -/
noncomputable def v09179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 1 ⟨6, 1789, 0, 0, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09180. -/
noncomputable def v09180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 2 ⟨6, 1789, 0, 0, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09181. -/
noncomputable def v09181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 3 ⟨6, 1789, 0, 0, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09182. -/
noncomputable def v09182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 4 ⟨6, 1789, 0, 0, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09183. -/
noncomputable def v09183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 5 ⟨6, 1789, 0, 0, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09184. -/
noncomputable def v09184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 6 ⟨6, 1789, 0, 2, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09185. -/
noncomputable def v09185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 7 ⟨6, 1789, 0, 2, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09186. -/
noncomputable def v09186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 8 ⟨6, 1789, 0, 2, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09187. -/
noncomputable def v09187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 9 ⟨6, 1789, 0, 2, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09188. -/
noncomputable def v09188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 10 ⟨6, 1789, 0, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09189. -/
noncomputable def v09189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 11 ⟨6, 1789, 0, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09190. -/
noncomputable def v09190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 12 ⟨6, 1789, 0, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09191. -/
noncomputable def v09191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 13 ⟨6, 1789, 0, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09192. -/
noncomputable def v09192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 14 ⟨6, 1789, 0, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09193. -/
noncomputable def v09193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 15 ⟨6, 1789, 0, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09194. -/
noncomputable def v09194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 16 ⟨6, 1789, 0, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09195. -/
noncomputable def v09195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 17 ⟨6, 1789, 0, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09196. -/
noncomputable def v09196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 18 ⟨6, 1789, 0, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09197. -/
noncomputable def v09197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 19 ⟨6, 1789, 0, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09198. -/
noncomputable def v09198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 20 ⟨6, 1789, 0, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09199. -/
noncomputable def v09199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 21 ⟨6, 1789, 0, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09200. -/
noncomputable def v09200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 22 ⟨6, 1789, 0, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09201. -/
noncomputable def v09201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 23 ⟨6, 1789, 0, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09202. -/
noncomputable def v09202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 24 ⟨6, 1789, 0, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09203. -/
noncomputable def v09203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 25 ⟨6, 1789, 0, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09204. -/
noncomputable def v09204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 26 ⟨6, 1789, 0, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09205. -/
noncomputable def v09205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 27 ⟨6, 1789, 0, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09206. -/
noncomputable def v09206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 28 ⟨6, 1789, 0, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09207. -/
noncomputable def v09207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 29 ⟨6, 1789, 0, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09208. -/
noncomputable def v09208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 30 ⟨6, 1789, 0, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09209. -/
noncomputable def v09209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 31 ⟨6, 1789, 0, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09210. -/
noncomputable def v09210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 32 ⟨6, 1789, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09211. -/
noncomputable def v09211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 33 ⟨6, 1789, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09212. -/
noncomputable def v09212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 34 ⟨6, 1789, 0, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09213. -/
noncomputable def v09213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 35 ⟨6, 1789, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09214. -/
noncomputable def v09214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 36 ⟨6, 1789, 0, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09215. -/
noncomputable def v09215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 37 ⟨6, 1789, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09216. -/
noncomputable def v09216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 38 ⟨6, 1789, 0, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09217. -/
noncomputable def v09217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 39 ⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09218. -/
noncomputable def v09218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 40 ⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09219. -/
noncomputable def v09219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 41 ⟨6, 1789, 2, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09220. -/
noncomputable def v09220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 42 ⟨6, 1789, 2, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09221. -/
noncomputable def v09221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 43 ⟨6, 1789, 2, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09222. -/
noncomputable def v09222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 44 ⟨6, 1789, 2, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09223. -/
noncomputable def v09223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 45 ⟨6, 1789, 2, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09224. -/
noncomputable def v09224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 46 ⟨6, 1789, 2, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09225. -/
noncomputable def v09225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 47 ⟨6, 1789, 2, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09226. -/
noncomputable def v09226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 48 ⟨6, 1789, 2, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09227. -/
noncomputable def v09227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 49 ⟨6, 1789, 2, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09228. -/
noncomputable def v09228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 50 ⟨6, 1789, 2, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09229. -/
noncomputable def v09229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 51 ⟨6, 1789, 2, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09230. -/
noncomputable def v09230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 52 ⟨6, 1789, 2, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09231. -/
noncomputable def v09231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 53 ⟨6, 1789, 2, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09232. -/
noncomputable def v09232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 54 ⟨6, 1789, 2, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09233. -/
noncomputable def v09233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 55 ⟨6, 1789, 2, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09234. -/
noncomputable def v09234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 56 ⟨6, 1789, 2, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09235. -/
noncomputable def v09235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 57 ⟨6, 1789, 2, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09236. -/
noncomputable def v09236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 58 ⟨6, 1789, 2, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09237. -/
noncomputable def v09237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 59 ⟨6, 1789, 2, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09238. -/
noncomputable def v09238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 60 ⟨6, 1789, 2, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09239. -/
noncomputable def v09239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 61 ⟨6, 1789, 2, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09240. -/
noncomputable def v09240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 62 ⟨6, 1789, 2, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09241. -/
noncomputable def v09241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 63 ⟨6, 1789, 2, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09242. -/
noncomputable def v09242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 64 ⟨6, 1789, 2, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09243. -/
noncomputable def v09243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 65 ⟨6, 1789, 2, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09244. -/
noncomputable def v09244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 66 ⟨6, 1789, 2, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09245. -/
noncomputable def v09245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 67 ⟨6, 1789, 2, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09246. -/
noncomputable def v09246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 68 ⟨6, 1789, 2, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09247. -/
noncomputable def v09247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 69 ⟨6, 1789, 2, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09248. -/
noncomputable def v09248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 70 ⟨6, 1789, 2, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09249. -/
noncomputable def v09249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 71 ⟨6, 1789, 2, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09250. -/
noncomputable def v09250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 72 ⟨6, 1789, 2, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09251. -/
noncomputable def v09251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 73 ⟨6, 1789, 2, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09252. -/
noncomputable def v09252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 74 ⟨6, 1789, 2, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09253. -/
noncomputable def v09253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 75 ⟨6, 1789, 2, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09254. -/
noncomputable def v09254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 76 ⟨6, 1789, 2, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09255. -/
noncomputable def v09255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 77 ⟨6, 1789, 2, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09256. -/
noncomputable def v09256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 78 ⟨6, 1789, 2, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09257. -/
noncomputable def v09257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 79 ⟨6, 1789, 2, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09258. -/
noncomputable def v09258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 80 ⟨6, 1789, 2, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09259. -/
noncomputable def v09259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 81 ⟨6, 1789, 2, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09260. -/
noncomputable def v09260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 82 ⟨6, 1789, 2, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09261. -/
noncomputable def v09261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 83 ⟨6, 1789, 2, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09262. -/
noncomputable def v09262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 84 ⟨6, 1789, 2, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09263. -/
noncomputable def v09263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 85 ⟨6, 1789, 2, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09264. -/
noncomputable def v09264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 86 ⟨6, 1789, 2, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09265. -/
noncomputable def v09265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 87 ⟨6, 1789, 2, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09266. -/
noncomputable def v09266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 88 ⟨6, 1789, 2, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09267. -/
noncomputable def v09267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 89 ⟨6, 1789, 2, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09268. -/
noncomputable def v09268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 90 ⟨6, 1789, 2, 10, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09269. -/
noncomputable def v09269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 91 ⟨6, 1789, 2, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09270. -/
noncomputable def v09270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 92 ⟨6, 1789, 2, 10, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09271. -/
noncomputable def v09271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 93 ⟨6, 1789, 2, 10, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09272. -/
noncomputable def v09272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 94 ⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09273. -/
noncomputable def v09273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 95 ⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09274. -/
noncomputable def v09274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 96 ⟨6, 1789, 4, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09275. -/
noncomputable def v09275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 97 ⟨6, 1789, 4, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09276. -/
noncomputable def v09276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 98 ⟨6, 1789, 4, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09277. -/
noncomputable def v09277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 99 ⟨6, 1789, 4, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09278. -/
noncomputable def v09278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 100 ⟨6, 1789, 4, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09279. -/
noncomputable def v09279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 101 ⟨6, 1789, 4, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09280. -/
noncomputable def v09280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 102 ⟨6, 1789, 4, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09281. -/
noncomputable def v09281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 103 ⟨6, 1789, 4, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09282. -/
noncomputable def v09282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 104 ⟨6, 1789, 4, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09283. -/
noncomputable def v09283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 105 ⟨6, 1789, 4, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09284. -/
noncomputable def v09284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 106 ⟨6, 1789, 4, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09285. -/
noncomputable def v09285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 107 ⟨6, 1789, 4, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09286. -/
noncomputable def v09286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 108 ⟨6, 1789, 4, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09287. -/
noncomputable def v09287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 109 ⟨6, 1789, 4, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09288. -/
noncomputable def v09288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 110 ⟨6, 1789, 4, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09289. -/
noncomputable def v09289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 111 ⟨6, 1789, 4, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09290. -/
noncomputable def v09290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 112 ⟨6, 1789, 4, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09291. -/
noncomputable def v09291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 113 ⟨6, 1789, 4, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09292. -/
noncomputable def v09292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 114 ⟨6, 1789, 4, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09293. -/
noncomputable def v09293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 115 ⟨6, 1789, 4, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09294. -/
noncomputable def v09294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 116 ⟨6, 1789, 4, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09295. -/
noncomputable def v09295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 117 ⟨6, 1789, 4, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09296. -/
noncomputable def v09296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 118 ⟨6, 1789, 4, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09297. -/
noncomputable def v09297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 119 ⟨6, 1789, 4, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09298. -/
noncomputable def v09298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 120 ⟨6, 1789, 5, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09299. -/
noncomputable def v09299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 121 ⟨6, 1789, 5, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09300. -/
noncomputable def v09300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 122 ⟨6, 1789, 5, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09301. -/
noncomputable def v09301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 123 ⟨6, 1789, 5, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09302. -/
noncomputable def v09302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 124 ⟨6, 1789, 5, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09303. -/
noncomputable def v09303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 125 ⟨6, 1789, 5, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09304. -/
noncomputable def v09304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 126 ⟨6, 1789, 5, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09305. -/
noncomputable def v09305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 127 ⟨6, 1789, 5, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09306. -/
noncomputable def v09306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 128 ⟨6, 1789, 5, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09307. -/
noncomputable def v09307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 129 ⟨6, 1789, 5, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09308. -/
noncomputable def v09308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 130 ⟨6, 1789, 5, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09309. -/
noncomputable def v09309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 131 ⟨6, 1789, 5, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09310. -/
noncomputable def v09310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 132 ⟨6, 1789, 5, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09311. -/
noncomputable def v09311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 133 ⟨6, 1789, 5, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09312. -/
noncomputable def v09312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 134 ⟨6, 1789, 5, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09313. -/
noncomputable def v09313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 135 ⟨6, 1789, 5, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09314. -/
noncomputable def v09314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 136 ⟨6, 1789, 5, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09315. -/
noncomputable def v09315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 137 ⟨6, 1789, 5, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09316. -/
noncomputable def v09316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 138 ⟨6, 1789, 5, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09317. -/
noncomputable def v09317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 139 ⟨6, 1789, 5, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09318. -/
noncomputable def v09318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 140 ⟨6, 1789, 6, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09319. -/
noncomputable def v09319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 141 ⟨6, 1789, 6, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09320. -/
noncomputable def v09320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 142 ⟨6, 1789, 6, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09321. -/
noncomputable def v09321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 143 ⟨6, 1789, 6, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09322. -/
noncomputable def v09322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 144 ⟨6, 1789, 6, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09323. -/
noncomputable def v09323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 145 ⟨6, 1789, 6, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09324. -/
noncomputable def v09324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 146 ⟨6, 1789, 6, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09325. -/
noncomputable def v09325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 147 ⟨6, 1789, 6, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09326. -/
noncomputable def v09326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 148 ⟨6, 1789, 6, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09327. -/
noncomputable def v09327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 149 ⟨6, 1789, 6, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09328. -/
noncomputable def v09328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 150 ⟨6, 1789, 6, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09329. -/
noncomputable def v09329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 151 ⟨6, 1789, 6, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09330. -/
noncomputable def v09330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 152 ⟨6, 1789, 6, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09331. -/
noncomputable def v09331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 153 ⟨6, 1789, 6, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09332. -/
noncomputable def v09332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 154 ⟨6, 1789, 6, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09333. -/
noncomputable def v09333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 155 ⟨6, 1789, 6, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09334. -/
noncomputable def v09334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 156 ⟨6, 1789, 6, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09335. -/
noncomputable def v09335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 157 ⟨6, 1789, 6, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09336. -/
noncomputable def v09336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 158 ⟨6, 1789, 6, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09337. -/
noncomputable def v09337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 159 ⟨6, 1789, 6, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09338. -/
noncomputable def v09338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 160 ⟨6, 1789, 6, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09339. -/
noncomputable def v09339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 161 ⟨6, 1789, 6, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09340. -/
noncomputable def v09340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 162 ⟨6, 1789, 6, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09341. -/
noncomputable def v09341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 163 ⟨6, 1789, 6, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09342. -/
noncomputable def v09342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 164 ⟨6, 1789, 6, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09343. -/
noncomputable def v09343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 165 ⟨6, 1789, 6, 10, #[0, 1, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09344. -/
noncomputable def v09344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 166 ⟨6, 1789, 6, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09345. -/
noncomputable def v09345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 167 ⟨6, 1789, 9, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09346. -/
noncomputable def v09346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 168 ⟨6, 1789, 9, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09347. -/
noncomputable def v09347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 169 ⟨6, 1789, 9, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09348. -/
noncomputable def v09348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 170 ⟨6, 1789, 9, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09349. -/
noncomputable def v09349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 171 ⟨6, 1789, 9, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09350. -/
noncomputable def v09350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 172 ⟨6, 1789, 9, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09351. -/
noncomputable def v09351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 173 ⟨6, 1789, 9, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09352. -/
noncomputable def v09352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 174 ⟨6, 1789, 9, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09353. -/
noncomputable def v09353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 175 ⟨6, 1789, 9, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09354. -/
noncomputable def v09354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 176 ⟨6, 1789, 9, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09355. -/
noncomputable def v09355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 177 ⟨6, 1789, 9, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09356. -/
noncomputable def v09356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 178 ⟨6, 1789, 9, 10, #[0, 1, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09357. -/
noncomputable def v09357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1789
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid 179 ⟨6, 1789, 9, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09358. -/
noncomputable def v09358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 0 ⟨6, 1791, 0, 0, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09359. -/
noncomputable def v09359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 1 ⟨6, 1791, 0, 0, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09360. -/
noncomputable def v09360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 2 ⟨6, 1791, 0, 0, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09361. -/
noncomputable def v09361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 3 ⟨6, 1791, 0, 0, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09362. -/
noncomputable def v09362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 4 ⟨6, 1791, 0, 0, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09363. -/
noncomputable def v09363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 5 ⟨6, 1791, 0, 0, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09364. -/
noncomputable def v09364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 6 ⟨6, 1791, 0, 1, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09365. -/
noncomputable def v09365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 7 ⟨6, 1791, 0, 1, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09366. -/
noncomputable def v09366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 8 ⟨6, 1791, 0, 1, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09367. -/
noncomputable def v09367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 9 ⟨6, 1791, 0, 1, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09368. -/
noncomputable def v09368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 10 ⟨6, 1791, 0, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09369. -/
noncomputable def v09369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 11 ⟨6, 1791, 0, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09370. -/
noncomputable def v09370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 12 ⟨6, 1791, 0, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09371. -/
noncomputable def v09371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 13 ⟨6, 1791, 0, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09372. -/
noncomputable def v09372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 14 ⟨6, 1791, 0, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09373. -/
noncomputable def v09373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 15 ⟨6, 1791, 0, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09374. -/
noncomputable def v09374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 16 ⟨6, 1791, 0, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09375. -/
noncomputable def v09375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 17 ⟨6, 1791, 0, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09376. -/
noncomputable def v09376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 18 ⟨6, 1791, 0, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09377. -/
noncomputable def v09377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 19 ⟨6, 1791, 0, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09378. -/
noncomputable def v09378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 20 ⟨6, 1791, 0, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09379. -/
noncomputable def v09379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 21 ⟨6, 1791, 0, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09380. -/
noncomputable def v09380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 22 ⟨6, 1791, 0, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09381. -/
noncomputable def v09381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 23 ⟨6, 1791, 0, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09382. -/
noncomputable def v09382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 24 ⟨6, 1791, 0, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09383. -/
noncomputable def v09383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 25 ⟨6, 1791, 0, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09384. -/
noncomputable def v09384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 26 ⟨6, 1791, 0, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09385. -/
noncomputable def v09385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 27 ⟨6, 1791, 0, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09386. -/
noncomputable def v09386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 28 ⟨6, 1791, 0, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09387. -/
noncomputable def v09387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 29 ⟨6, 1791, 0, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09388. -/
noncomputable def v09388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 30 ⟨6, 1791, 0, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09389. -/
noncomputable def v09389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 31 ⟨6, 1791, 0, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09390. -/
noncomputable def v09390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 32 ⟨6, 1791, 0, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09391. -/
noncomputable def v09391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 33 ⟨6, 1791, 0, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09392. -/
noncomputable def v09392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 34 ⟨6, 1791, 0, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09393. -/
noncomputable def v09393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 35 ⟨6, 1791, 0, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09394. -/
noncomputable def v09394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 36 ⟨6, 1791, 0, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09395. -/
noncomputable def v09395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 37 ⟨6, 1791, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09396. -/
noncomputable def v09396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 38 ⟨6, 1791, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09397. -/
noncomputable def v09397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 39 ⟨6, 1791, 0, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09398. -/
noncomputable def v09398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 40 ⟨6, 1791, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09399. -/
noncomputable def v09399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 41 ⟨6, 1791, 0, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09400. -/
noncomputable def v09400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 42 ⟨6, 1791, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09401. -/
noncomputable def v09401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 43 ⟨6, 1791, 0, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09402. -/
noncomputable def v09402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 44 ⟨6, 1791, 2, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09403. -/
noncomputable def v09403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 45 ⟨6, 1791, 2, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09404. -/
noncomputable def v09404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 46 ⟨6, 1791, 2, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09405. -/
noncomputable def v09405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 47 ⟨6, 1791, 2, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09406. -/
noncomputable def v09406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 48 ⟨6, 1791, 2, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09407. -/
noncomputable def v09407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 49 ⟨6, 1791, 2, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09408. -/
noncomputable def v09408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 50 ⟨6, 1791, 2, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09409. -/
noncomputable def v09409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 51 ⟨6, 1791, 2, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09410. -/
noncomputable def v09410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 52 ⟨6, 1791, 2, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09411. -/
noncomputable def v09411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 53 ⟨6, 1791, 2, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09412. -/
noncomputable def v09412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 54 ⟨6, 1791, 2, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09413. -/
noncomputable def v09413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 55 ⟨6, 1791, 2, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09414. -/
noncomputable def v09414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 56 ⟨6, 1791, 2, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09415. -/
noncomputable def v09415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 57 ⟨6, 1791, 2, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09416. -/
noncomputable def v09416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 58 ⟨6, 1791, 2, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09417. -/
noncomputable def v09417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 59 ⟨6, 1791, 2, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09418. -/
noncomputable def v09418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 60 ⟨6, 1791, 2, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09419. -/
noncomputable def v09419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 61 ⟨6, 1791, 2, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09420. -/
noncomputable def v09420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 62 ⟨6, 1791, 2, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09421. -/
noncomputable def v09421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 63 ⟨6, 1791, 2, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09422. -/
noncomputable def v09422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 64 ⟨6, 1791, 2, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09423. -/
noncomputable def v09423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 65 ⟨6, 1791, 2, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09424. -/
noncomputable def v09424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 66 ⟨6, 1791, 2, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09425. -/
noncomputable def v09425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 67 ⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09426. -/
noncomputable def v09426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 68 ⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09427. -/
noncomputable def v09427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 69 ⟨6, 1791, 2, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09428. -/
noncomputable def v09428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 70 ⟨6, 1791, 2, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09429. -/
noncomputable def v09429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 71 ⟨6, 1791, 2, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09430. -/
noncomputable def v09430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 72 ⟨6, 1791, 2, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09431. -/
noncomputable def v09431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 73 ⟨6, 1791, 2, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09432. -/
noncomputable def v09432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 74 ⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09433. -/
noncomputable def v09433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 75 ⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09434. -/
noncomputable def v09434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 76 ⟨6, 1791, 2, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09435. -/
noncomputable def v09435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 77 ⟨6, 1791, 2, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09436. -/
noncomputable def v09436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 78 ⟨6, 1791, 2, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09437. -/
noncomputable def v09437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 79 ⟨6, 1791, 2, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09438. -/
noncomputable def v09438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 80 ⟨6, 1791, 2, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09439. -/
noncomputable def v09439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 81 ⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09440. -/
noncomputable def v09440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 82 ⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09441. -/
noncomputable def v09441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 83 ⟨6, 1791, 4, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09442. -/
noncomputable def v09442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 84 ⟨6, 1791, 4, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09443. -/
noncomputable def v09443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 85 ⟨6, 1791, 4, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09444. -/
noncomputable def v09444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 86 ⟨6, 1791, 4, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09445. -/
noncomputable def v09445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 87 ⟨6, 1791, 4, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09446. -/
noncomputable def v09446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 88 ⟨6, 1791, 4, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09447. -/
noncomputable def v09447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 89 ⟨6, 1791, 4, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09448. -/
noncomputable def v09448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 90 ⟨6, 1791, 4, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09449. -/
noncomputable def v09449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 91 ⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09450. -/
noncomputable def v09450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 92 ⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09451. -/
noncomputable def v09451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 93 ⟨6, 1791, 4, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09452. -/
noncomputable def v09452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 94 ⟨6, 1791, 4, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09453. -/
noncomputable def v09453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 95 ⟨6, 1791, 4, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09454. -/
noncomputable def v09454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 96 ⟨6, 1791, 4, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09455. -/
noncomputable def v09455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 97 ⟨6, 1791, 4, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09456. -/
noncomputable def v09456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 98 ⟨6, 1791, 5, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09457. -/
noncomputable def v09457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 99 ⟨6, 1791, 5, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09458. -/
noncomputable def v09458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 100 ⟨6, 1791, 5, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09459. -/
noncomputable def v09459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 101 ⟨6, 1791, 5, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09460. -/
noncomputable def v09460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 102 ⟨6, 1791, 5, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09461. -/
noncomputable def v09461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 103 ⟨6, 1791, 5, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09462. -/
noncomputable def v09462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 104 ⟨6, 1791, 5, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09463. -/
noncomputable def v09463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 105 ⟨6, 1791, 5, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09464. -/
noncomputable def v09464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 106 ⟨6, 1791, 5, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09465. -/
noncomputable def v09465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 107 ⟨6, 1791, 5, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09466. -/
noncomputable def v09466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 108 ⟨6, 1791, 5, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09467. -/
noncomputable def v09467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 109 ⟨6, 1791, 5, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09468. -/
noncomputable def v09468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 110 ⟨6, 1791, 6, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09469. -/
noncomputable def v09469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 111 ⟨6, 1791, 6, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09470. -/
noncomputable def v09470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 112 ⟨6, 1791, 6, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09471. -/
noncomputable def v09471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 113 ⟨6, 1791, 6, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09472. -/
noncomputable def v09472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 114 ⟨6, 1791, 6, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09473. -/
noncomputable def v09473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 115 ⟨6, 1791, 6, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09474. -/
noncomputable def v09474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 116 ⟨6, 1791, 6, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09475. -/
noncomputable def v09475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 117 ⟨6, 1791, 6, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09476. -/
noncomputable def v09476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 118 ⟨6, 1791, 6, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09477. -/
noncomputable def v09477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 119 ⟨6, 1791, 6, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09478. -/
noncomputable def v09478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 120 ⟨6, 1791, 6, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09479. -/
noncomputable def v09479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 121 ⟨6, 1791, 6, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09480. -/
noncomputable def v09480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 122 ⟨6, 1791, 6, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09481. -/
noncomputable def v09481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 123 ⟨6, 1791, 6, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09482. -/
noncomputable def v09482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 124 ⟨6, 1791, 6, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09483. -/
noncomputable def v09483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 125 ⟨6, 1791, 6, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09484. -/
noncomputable def v09484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 126 ⟨6, 1791, 6, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09485. -/
noncomputable def v09485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 127 ⟨6, 1791, 6, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09486. -/
noncomputable def v09486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 128 ⟨6, 1791, 6, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09487. -/
noncomputable def v09487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 129 ⟨6, 1791, 6, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09488. -/
noncomputable def v09488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 130 ⟨6, 1791, 6, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09489. -/
noncomputable def v09489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 131 ⟨6, 1791, 6, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09490. -/
noncomputable def v09490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 132 ⟨6, 1791, 6, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09491. -/
noncomputable def v09491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1791
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid 133 ⟨6, 1791, 6, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09492. -/
noncomputable def v09492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1880
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid 0 ⟨6, 1880, 3, 3, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09493. -/
noncomputable def v09493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1880
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid 1 ⟨6, 1880, 3, 3, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09494. -/
noncomputable def v09494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1880
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid 2 ⟨6, 1880, 3, 3, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09495. -/
noncomputable def v09495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1880
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid 3 ⟨6, 1880, 3, 3, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09496. -/
noncomputable def v09496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1880
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid 4 ⟨6, 1880, 3, 4, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09497. -/
noncomputable def v09497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1880
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid 5 ⟨6, 1880, 3, 4, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09498. -/
noncomputable def v09498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1880
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid 6 ⟨6, 1880, 3, 4, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09499. -/
noncomputable def v09499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1880
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid 7 ⟨6, 1880, 3, 4, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09500. -/
noncomputable def v09500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1880
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid 8 ⟨6, 1880, 3, 4, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09501. -/
noncomputable def v09501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1880
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid 9 ⟨6, 1880, 3, 6, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09502. -/
noncomputable def v09502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1880
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid 10 ⟨6, 1880, 3, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09503. -/
noncomputable def v09503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1880
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid 11 ⟨6, 1880, 3, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09504. -/
noncomputable def v09504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1880
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid 12 ⟨6, 1880, 3, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09505. -/
noncomputable def v09505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1880
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid 13 ⟨6, 1880, 3, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09506. -/
noncomputable def v09506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1880
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid 14 ⟨6, 1880, 3, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09507. -/
noncomputable def v09507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1880
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid 15 ⟨6, 1880, 3, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09508. -/
noncomputable def v09508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 0 ⟨6, 1881, 0, 0, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09509. -/
noncomputable def v09509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 1 ⟨6, 1881, 0, 0, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09510. -/
noncomputable def v09510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 2 ⟨6, 1881, 0, 0, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09511. -/
noncomputable def v09511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 3 ⟨6, 1881, 0, 0, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09512. -/
noncomputable def v09512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 4 ⟨6, 1881, 0, 0, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09513. -/
noncomputable def v09513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 5 ⟨6, 1881, 0, 3, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09514. -/
noncomputable def v09514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 6 ⟨6, 1881, 0, 3, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09515. -/
noncomputable def v09515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 7 ⟨6, 1881, 0, 3, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09516. -/
noncomputable def v09516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 8 ⟨6, 1881, 0, 3, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09517. -/
noncomputable def v09517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 9 ⟨6, 1881, 0, 3, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09518. -/
noncomputable def v09518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 10 ⟨6, 1881, 0, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09519. -/
noncomputable def v09519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 11 ⟨6, 1881, 0, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09520. -/
noncomputable def v09520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 12 ⟨6, 1881, 0, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09521. -/
noncomputable def v09521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 13 ⟨6, 1881, 0, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09522. -/
noncomputable def v09522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 14 ⟨6, 1881, 0, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09523. -/
noncomputable def v09523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 15 ⟨6, 1881, 0, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09524. -/
noncomputable def v09524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 16 ⟨6, 1881, 0, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09525. -/
noncomputable def v09525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 17 ⟨6, 1881, 0, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09526. -/
noncomputable def v09526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 18 ⟨6, 1881, 0, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09527. -/
noncomputable def v09527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 19 ⟨6, 1881, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09528. -/
noncomputable def v09528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 20 ⟨6, 1881, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09529. -/
noncomputable def v09529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 21 ⟨6, 1881, 0, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09530. -/
noncomputable def v09530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 22 ⟨6, 1881, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09531. -/
noncomputable def v09531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 23 ⟨6, 1881, 0, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09532. -/
noncomputable def v09532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 24 ⟨6, 1881, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09533. -/
noncomputable def v09533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 25 ⟨6, 1881, 0, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09534. -/
noncomputable def v09534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 26 ⟨6, 1881, 3, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09535. -/
noncomputable def v09535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 27 ⟨6, 1881, 3, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09536. -/
noncomputable def v09536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 28 ⟨6, 1881, 3, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09537. -/
noncomputable def v09537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 29 ⟨6, 1881, 3, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09538. -/
noncomputable def v09538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 30 ⟨6, 1881, 3, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09539. -/
noncomputable def v09539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 31 ⟨6, 1881, 3, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09540. -/
noncomputable def v09540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 32 ⟨6, 1881, 3, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09541. -/
noncomputable def v09541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 33 ⟨6, 1881, 3, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09542. -/
noncomputable def v09542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 34 ⟨6, 1881, 3, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09543. -/
noncomputable def v09543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 35 ⟨6, 1881, 3, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09544. -/
noncomputable def v09544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 36 ⟨6, 1881, 3, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09545. -/
noncomputable def v09545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 37 ⟨6, 1881, 3, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09546. -/
noncomputable def v09546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 38 ⟨6, 1881, 3, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09547. -/
noncomputable def v09547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 39 ⟨6, 1881, 3, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09548. -/
noncomputable def v09548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 40 ⟨6, 1881, 3, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09549. -/
noncomputable def v09549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 41 ⟨6, 1881, 3, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09550. -/
noncomputable def v09550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 42 ⟨6, 1881, 3, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09551. -/
noncomputable def v09551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 43 ⟨6, 1881, 3, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09552. -/
noncomputable def v09552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 44 ⟨6, 1881, 3, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09553. -/
noncomputable def v09553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 45 ⟨6, 1881, 3, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09554. -/
noncomputable def v09554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 46 ⟨6, 1881, 3, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09555. -/
noncomputable def v09555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 47 ⟨6, 1881, 3, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09556. -/
noncomputable def v09556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 48 ⟨6, 1881, 3, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09557. -/
noncomputable def v09557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 49 ⟨6, 1881, 3, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09558. -/
noncomputable def v09558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 50 ⟨6, 1881, 3, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09559. -/
noncomputable def v09559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 51 ⟨6, 1881, 3, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09560. -/
noncomputable def v09560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 52 ⟨6, 1881, 3, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09561. -/
noncomputable def v09561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 53 ⟨6, 1881, 3, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09562. -/
noncomputable def v09562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 54 ⟨6, 1881, 3, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09563. -/
noncomputable def v09563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 55 ⟨6, 1881, 3, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09564. -/
noncomputable def v09564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 56 ⟨6, 1881, 3, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09565. -/
noncomputable def v09565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 57 ⟨6, 1881, 3, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09566. -/
noncomputable def v09566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 58 ⟨6, 1881, 3, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09567. -/
noncomputable def v09567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 59 ⟨6, 1881, 3, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09568. -/
noncomputable def v09568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 60 ⟨6, 1881, 3, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09569. -/
noncomputable def v09569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 61 ⟨6, 1881, 3, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09570. -/
noncomputable def v09570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 62 ⟨6, 1881, 3, 10, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09571. -/
noncomputable def v09571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 63 ⟨6, 1881, 3, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09572. -/
noncomputable def v09572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 64 ⟨6, 1881, 3, 10, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09573. -/
noncomputable def v09573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 65 ⟨6, 1881, 3, 10, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09574. -/
noncomputable def v09574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 66 ⟨6, 1881, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09575. -/
noncomputable def v09575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 67 ⟨6, 1881, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09576. -/
noncomputable def v09576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 68 ⟨6, 1881, 4, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09577. -/
noncomputable def v09577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 69 ⟨6, 1881, 4, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09578. -/
noncomputable def v09578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 70 ⟨6, 1881, 4, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09579. -/
noncomputable def v09579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 71 ⟨6, 1881, 4, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09580. -/
noncomputable def v09580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 72 ⟨6, 1881, 4, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09581. -/
noncomputable def v09581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 73 ⟨6, 1881, 4, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09582. -/
noncomputable def v09582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 74 ⟨6, 1881, 4, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09583. -/
noncomputable def v09583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 75 ⟨6, 1881, 4, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09584. -/
noncomputable def v09584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 76 ⟨6, 1881, 4, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09585. -/
noncomputable def v09585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 77 ⟨6, 1881, 4, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09586. -/
noncomputable def v09586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 78 ⟨6, 1881, 4, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09587. -/
noncomputable def v09587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 79 ⟨6, 1881, 4, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09588. -/
noncomputable def v09588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 80 ⟨6, 1881, 4, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09589. -/
noncomputable def v09589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 81 ⟨6, 1881, 4, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09590. -/
noncomputable def v09590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 82 ⟨6, 1881, 4, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09591. -/
noncomputable def v09591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 83 ⟨6, 1881, 4, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09592. -/
noncomputable def v09592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 84 ⟨6, 1881, 4, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09593. -/
noncomputable def v09593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 85 ⟨6, 1881, 4, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09594. -/
noncomputable def v09594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 86 ⟨6, 1881, 4, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09595. -/
noncomputable def v09595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 87 ⟨6, 1881, 4, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09596. -/
noncomputable def v09596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 88 ⟨6, 1881, 4, 10, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09597. -/
noncomputable def v09597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 89 ⟨6, 1881, 4, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09598. -/
noncomputable def v09598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 90 ⟨6, 1881, 4, 10, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09599. -/
noncomputable def v09599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 91 ⟨6, 1881, 4, 10, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09600. -/
noncomputable def v09600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 92 ⟨6, 1881, 9, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09601. -/
noncomputable def v09601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 93 ⟨6, 1881, 9, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09602. -/
noncomputable def v09602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 94 ⟨6, 1881, 9, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09603. -/
noncomputable def v09603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 95 ⟨6, 1881, 9, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09604. -/
noncomputable def v09604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 96 ⟨6, 1881, 9, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09605. -/
noncomputable def v09605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 97 ⟨6, 1881, 9, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09606. -/
noncomputable def v09606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 98 ⟨6, 1881, 9, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09607. -/
noncomputable def v09607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 99 ⟨6, 1881, 9, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09608. -/
noncomputable def v09608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 100 ⟨6, 1881, 9, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09609. -/
noncomputable def v09609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 101 ⟨6, 1881, 9, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09610. -/
noncomputable def v09610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 102 ⟨6, 1881, 9, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09611. -/
noncomputable def v09611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1881
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid 103 ⟨6, 1881, 9, 10, #[0, 1, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09612. -/
noncomputable def v09612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 0 ⟨6, 1883, 0, 0, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09613. -/
noncomputable def v09613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 1 ⟨6, 1883, 0, 0, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09614. -/
noncomputable def v09614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 2 ⟨6, 1883, 0, 0, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09615. -/
noncomputable def v09615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 3 ⟨6, 1883, 0, 0, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09616. -/
noncomputable def v09616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 4 ⟨6, 1883, 0, 0, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09617. -/
noncomputable def v09617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 5 ⟨6, 1883, 0, 0, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09618. -/
noncomputable def v09618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 6 ⟨6, 1883, 0, 0, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09619. -/
noncomputable def v09619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 7 ⟨6, 1883, 0, 1, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09620. -/
noncomputable def v09620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 8 ⟨6, 1883, 0, 1, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09621. -/
noncomputable def v09621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 9 ⟨6, 1883, 0, 1, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09622. -/
noncomputable def v09622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 10 ⟨6, 1883, 0, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09623. -/
noncomputable def v09623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 11 ⟨6, 1883, 0, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09624. -/
noncomputable def v09624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 12 ⟨6, 1883, 0, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09625. -/
noncomputable def v09625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 13 ⟨6, 1883, 0, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09626. -/
noncomputable def v09626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 14 ⟨6, 1883, 0, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09627. -/
noncomputable def v09627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 15 ⟨6, 1883, 0, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09628. -/
noncomputable def v09628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 16 ⟨6, 1883, 0, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09629. -/
noncomputable def v09629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 17 ⟨6, 1883, 0, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09630. -/
noncomputable def v09630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 18 ⟨6, 1883, 0, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09631. -/
noncomputable def v09631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 19 ⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09632. -/
noncomputable def v09632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 20 ⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09633. -/
noncomputable def v09633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 21 ⟨6, 1883, 0, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09634. -/
noncomputable def v09634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 22 ⟨6, 1883, 0, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09635. -/
noncomputable def v09635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 23 ⟨6, 1883, 0, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09636. -/
noncomputable def v09636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 24 ⟨6, 1883, 0, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09637. -/
noncomputable def v09637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 25 ⟨6, 1883, 0, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09638. -/
noncomputable def v09638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 26 ⟨6, 1883, 0, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09639. -/
noncomputable def v09639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 27 ⟨6, 1883, 0, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09640. -/
noncomputable def v09640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 28 ⟨6, 1883, 0, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09641. -/
noncomputable def v09641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 29 ⟨6, 1883, 0, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09642. -/
noncomputable def v09642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 30 ⟨6, 1883, 0, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09643. -/
noncomputable def v09643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 31 ⟨6, 1883, 0, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09644. -/
noncomputable def v09644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 32 ⟨6, 1883, 0, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09645. -/
noncomputable def v09645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 33 ⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09646. -/
noncomputable def v09646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 34 ⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09647. -/
noncomputable def v09647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 35 ⟨6, 1883, 0, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09648. -/
noncomputable def v09648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 36 ⟨6, 1883, 0, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09649. -/
noncomputable def v09649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 37 ⟨6, 1883, 0, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09650. -/
noncomputable def v09650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 38 ⟨6, 1883, 0, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09651. -/
noncomputable def v09651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 39 ⟨6, 1883, 0, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09652. -/
noncomputable def v09652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 40 ⟨6, 1883, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09653. -/
noncomputable def v09653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 41 ⟨6, 1883, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09654. -/
noncomputable def v09654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 42 ⟨6, 1883, 0, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09655. -/
noncomputable def v09655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 43 ⟨6, 1883, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09656. -/
noncomputable def v09656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 44 ⟨6, 1883, 0, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09657. -/
noncomputable def v09657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 45 ⟨6, 1883, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09658. -/
noncomputable def v09658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 46 ⟨6, 1883, 0, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09659. -/
noncomputable def v09659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 47 ⟨6, 1883, 0, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09660. -/
noncomputable def v09660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 48 ⟨6, 1883, 0, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09661. -/
noncomputable def v09661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 49 ⟨6, 1883, 0, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09662. -/
noncomputable def v09662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 50 ⟨6, 1883, 0, 10, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09663. -/
noncomputable def v09663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 51 ⟨6, 1883, 0, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09664. -/
noncomputable def v09664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 52 ⟨6, 1883, 0, 10, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09665. -/
noncomputable def v09665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 53 ⟨6, 1883, 0, 10, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09666. -/
noncomputable def v09666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 54 ⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09667. -/
noncomputable def v09667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 55 ⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09668. -/
noncomputable def v09668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 56 ⟨6, 1883, 3, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09669. -/
noncomputable def v09669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 57 ⟨6, 1883, 3, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09670. -/
noncomputable def v09670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 58 ⟨6, 1883, 3, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09671. -/
noncomputable def v09671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 59 ⟨6, 1883, 3, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09672. -/
noncomputable def v09672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 60 ⟨6, 1883, 3, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09673. -/
noncomputable def v09673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 61 ⟨6, 1883, 3, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09674. -/
noncomputable def v09674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 62 ⟨6, 1883, 3, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09675. -/
noncomputable def v09675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 63 ⟨6, 1883, 3, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09676. -/
noncomputable def v09676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 64 ⟨6, 1883, 3, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09677. -/
noncomputable def v09677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 65 ⟨6, 1883, 3, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09678. -/
noncomputable def v09678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 66 ⟨6, 1883, 3, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09679. -/
noncomputable def v09679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 67 ⟨6, 1883, 3, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09680. -/
noncomputable def v09680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 68 ⟨6, 1883, 3, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09681. -/
noncomputable def v09681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 69 ⟨6, 1883, 3, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09682. -/
noncomputable def v09682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 70 ⟨6, 1883, 3, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09683. -/
noncomputable def v09683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 71 ⟨6, 1883, 3, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09684. -/
noncomputable def v09684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 72 ⟨6, 1883, 3, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09685. -/
noncomputable def v09685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 73 ⟨6, 1883, 3, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09686. -/
noncomputable def v09686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 74 ⟨6, 1883, 3, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09687. -/
noncomputable def v09687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 75 ⟨6, 1883, 3, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09688. -/
noncomputable def v09688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 76 ⟨6, 1883, 3, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09689. -/
noncomputable def v09689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 77 ⟨6, 1883, 3, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09690. -/
noncomputable def v09690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 78 ⟨6, 1883, 3, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09691. -/
noncomputable def v09691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 79 ⟨6, 1883, 3, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09692. -/
noncomputable def v09692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 80 ⟨6, 1883, 3, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09693. -/
noncomputable def v09693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 81 ⟨6, 1883, 3, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09694. -/
noncomputable def v09694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 82 ⟨6, 1883, 3, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09695. -/
noncomputable def v09695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 83 ⟨6, 1883, 3, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09696. -/
noncomputable def v09696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 84 ⟨6, 1883, 3, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09697. -/
noncomputable def v09697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 85 ⟨6, 1883, 3, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09698. -/
noncomputable def v09698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 86 ⟨6, 1883, 3, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09699. -/
noncomputable def v09699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 87 ⟨6, 1883, 3, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09700. -/
noncomputable def v09700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 88 ⟨6, 1883, 3, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09701. -/
noncomputable def v09701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 89 ⟨6, 1883, 3, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09702. -/
noncomputable def v09702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 90 ⟨6, 1883, 3, 10, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09703. -/
noncomputable def v09703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 91 ⟨6, 1883, 3, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09704. -/
noncomputable def v09704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 92 ⟨6, 1883, 3, 10, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09705. -/
noncomputable def v09705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 93 ⟨6, 1883, 3, 10, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09706. -/
noncomputable def v09706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 94 ⟨6, 1883, 6, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09707. -/
noncomputable def v09707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 95 ⟨6, 1883, 6, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09708. -/
noncomputable def v09708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 96 ⟨6, 1883, 6, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09709. -/
noncomputable def v09709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 97 ⟨6, 1883, 6, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09710. -/
noncomputable def v09710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 98 ⟨6, 1883, 6, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09711. -/
noncomputable def v09711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 99 ⟨6, 1883, 6, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09712. -/
noncomputable def v09712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 100 ⟨6, 1883, 6, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09713. -/
noncomputable def v09713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 101 ⟨6, 1883, 6, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09714. -/
noncomputable def v09714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 102 ⟨6, 1883, 6, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09715. -/
noncomputable def v09715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 103 ⟨6, 1883, 6, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09716. -/
noncomputable def v09716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 104 ⟨6, 1883, 6, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09717. -/
noncomputable def v09717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 105 ⟨6, 1883, 6, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09718. -/
noncomputable def v09718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 106 ⟨6, 1883, 6, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09719. -/
noncomputable def v09719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 107 ⟨6, 1883, 6, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09720. -/
noncomputable def v09720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 108 ⟨6, 1883, 6, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09721. -/
noncomputable def v09721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 109 ⟨6, 1883, 6, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09722. -/
noncomputable def v09722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 110 ⟨6, 1883, 6, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09723. -/
noncomputable def v09723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 111 ⟨6, 1883, 6, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09724. -/
noncomputable def v09724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 112 ⟨6, 1883, 6, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09725. -/
noncomputable def v09725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 113 ⟨6, 1883, 6, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09726. -/
noncomputable def v09726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 114 ⟨6, 1883, 6, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09727. -/
noncomputable def v09727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 115 ⟨6, 1883, 6, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09728. -/
noncomputable def v09728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 116 ⟨6, 1883, 6, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09729. -/
noncomputable def v09729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 117 ⟨6, 1883, 6, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09730. -/
noncomputable def v09730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 118 ⟨6, 1883, 6, 10, #[0, 1, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09731. -/
noncomputable def v09731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 119 ⟨6, 1883, 6, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09732. -/
noncomputable def v09732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 120 ⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09733. -/
noncomputable def v09733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 121 ⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09734. -/
noncomputable def v09734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 122 ⟨6, 1883, 8, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09735. -/
noncomputable def v09735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 123 ⟨6, 1883, 8, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09736. -/
noncomputable def v09736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 124 ⟨6, 1883, 8, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09737. -/
noncomputable def v09737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 125 ⟨6, 1883, 8, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09738. -/
noncomputable def v09738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 126 ⟨6, 1883, 8, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09739. -/
noncomputable def v09739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 127 ⟨6, 1883, 8, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09740. -/
noncomputable def v09740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 128 ⟨6, 1883, 8, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09741. -/
noncomputable def v09741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 129 ⟨6, 1883, 8, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09742. -/
noncomputable def v09742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 130 ⟨6, 1883, 8, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09743. -/
noncomputable def v09743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1883
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid 131 ⟨6, 1883, 8, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09744. -/
noncomputable def v09744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 0 ⟨6, 1884, 2, 2, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09745. -/
noncomputable def v09745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 1 ⟨6, 1884, 2, 2, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09746. -/
noncomputable def v09746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 2 ⟨6, 1884, 2, 2, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09747. -/
noncomputable def v09747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 3 ⟨6, 1884, 2, 3, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09748. -/
noncomputable def v09748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 4 ⟨6, 1884, 2, 3, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09749. -/
noncomputable def v09749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 5 ⟨6, 1884, 2, 3, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09750. -/
noncomputable def v09750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 6 ⟨6, 1884, 2, 3, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09751. -/
noncomputable def v09751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 7 ⟨6, 1884, 2, 3, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09752. -/
noncomputable def v09752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 8 ⟨6, 1884, 2, 3, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09753. -/
noncomputable def v09753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 9 ⟨6, 1884, 2, 3, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09754. -/
noncomputable def v09754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 10 ⟨6, 1884, 2, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09755. -/
noncomputable def v09755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 11 ⟨6, 1884, 2, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09756. -/
noncomputable def v09756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 12 ⟨6, 1884, 2, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09757. -/
noncomputable def v09757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 13 ⟨6, 1884, 2, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09758. -/
noncomputable def v09758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 14 ⟨6, 1884, 3, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09759. -/
noncomputable def v09759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 15 ⟨6, 1884, 3, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09760. -/
noncomputable def v09760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 16 ⟨6, 1884, 3, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09761. -/
noncomputable def v09761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 17 ⟨6, 1884, 3, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09762. -/
noncomputable def v09762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 18 ⟨6, 1884, 3, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09763. -/
noncomputable def v09763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 19 ⟨6, 1884, 3, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09764. -/
noncomputable def v09764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 20 ⟨6, 1884, 3, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09765. -/
noncomputable def v09765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 21 ⟨6, 1884, 3, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09766. -/
noncomputable def v09766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 22 ⟨6, 1884, 3, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09767. -/
noncomputable def v09767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 23 ⟨6, 1884, 3, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09768. -/
noncomputable def v09768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 24 ⟨6, 1884, 3, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09769. -/
noncomputable def v09769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 25 ⟨6, 1884, 3, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09770. -/
noncomputable def v09770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 26 ⟨6, 1884, 3, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09771. -/
noncomputable def v09771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 27 ⟨6, 1884, 3, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09772. -/
noncomputable def v09772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 28 ⟨6, 1884, 3, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09773. -/
noncomputable def v09773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 29 ⟨6, 1884, 3, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09774. -/
noncomputable def v09774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 30 ⟨6, 1884, 3, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09775. -/
noncomputable def v09775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 31 ⟨6, 1884, 3, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09776. -/
noncomputable def v09776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 32 ⟨6, 1884, 3, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09777. -/
noncomputable def v09777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 33 ⟨6, 1884, 3, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09778. -/
noncomputable def v09778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 34 ⟨6, 1884, 3, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09779. -/
noncomputable def v09779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 35 ⟨6, 1884, 3, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09780. -/
noncomputable def v09780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 36 ⟨6, 1884, 3, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09781. -/
noncomputable def v09781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 37 ⟨6, 1884, 3, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09782. -/
noncomputable def v09782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 38 ⟨6, 1884, 3, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09783. -/
noncomputable def v09783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 39 ⟨6, 1884, 3, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09784. -/
noncomputable def v09784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 40 ⟨6, 1884, 3, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09785. -/
noncomputable def v09785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 41 ⟨6, 1884, 3, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09786. -/
noncomputable def v09786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 42 ⟨6, 1884, 3, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09787. -/
noncomputable def v09787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 43 ⟨6, 1884, 3, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09788. -/
noncomputable def v09788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 44 ⟨6, 1884, 3, 10, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09789. -/
noncomputable def v09789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 45 ⟨6, 1884, 3, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09790. -/
noncomputable def v09790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 46 ⟨6, 1884, 3, 10, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09791. -/
noncomputable def v09791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 47 ⟨6, 1884, 3, 10, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09792. -/
noncomputable def v09792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 48 ⟨6, 1884, 8, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09793. -/
noncomputable def v09793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 49 ⟨6, 1884, 8, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09794. -/
noncomputable def v09794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 50 ⟨6, 1884, 8, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09795. -/
noncomputable def v09795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 51 ⟨6, 1884, 8, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09796. -/
noncomputable def v09796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 52 ⟨6, 1884, 8, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09797. -/
noncomputable def v09797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 53 ⟨6, 1884, 8, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 09798. -/
noncomputable def v09798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1884
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid 54 ⟨6, 1884, 8, 10, #[0, 0, 0, 1, 0,
    0]⟩ rfl
end EN.Certificate.SharedKeys
