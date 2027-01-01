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
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048565

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The canonical keys on 7 active vertices and adjacency mask 48125. -/
noncomputable def group7Mask48125 : List PatternKey := [⟨7, 48125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48125, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125,
    0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 0, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 0, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 2, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48125, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48125, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125,
    2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 2, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 4, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48125, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48125, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 48125, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48125, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125,
    5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 5, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 5, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48125, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48125, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 6, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48125, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48125, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125,
    7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 7, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 7, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 9, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48125, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48125, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 11, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48125, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48125, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48125, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_48125_valid : ∀ k ∈ group7Mask48125, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48125 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 31185. -/
noncomputable def v31185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 0 ⟨7, 48125, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31186. -/
noncomputable def v31186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 1 ⟨7, 48125, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31187. -/
noncomputable def v31187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 2 ⟨7, 48125, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31188. -/
noncomputable def v31188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 3 ⟨7, 48125, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31189. -/
noncomputable def v31189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 4 ⟨7, 48125, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31190. -/
noncomputable def v31190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 5 ⟨7, 48125, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31191. -/
noncomputable def v31191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 6 ⟨7, 48125, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31192. -/
noncomputable def v31192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 7 ⟨7, 48125, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31193. -/
noncomputable def v31193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 8 ⟨7, 48125, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31194. -/
noncomputable def v31194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 9 ⟨7, 48125, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31195. -/
noncomputable def v31195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 10 ⟨7, 48125, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31196. -/
noncomputable def v31196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 11 ⟨7, 48125, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31197. -/
noncomputable def v31197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 12 ⟨7, 48125, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31198. -/
noncomputable def v31198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 13 ⟨7, 48125, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31199. -/
noncomputable def v31199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 14 ⟨7, 48125, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31200. -/
noncomputable def v31200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 15 ⟨7, 48125, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31201. -/
noncomputable def v31201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 16 ⟨7, 48125, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31202. -/
noncomputable def v31202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 17 ⟨7, 48125, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31203. -/
noncomputable def v31203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 18 ⟨7, 48125, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31204. -/
noncomputable def v31204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 19 ⟨7, 48125, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31205. -/
noncomputable def v31205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 20 ⟨7, 48125, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31206. -/
noncomputable def v31206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 21 ⟨7, 48125, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31207. -/
noncomputable def v31207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 22 ⟨7, 48125, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31208. -/
noncomputable def v31208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 23 ⟨7, 48125, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31209. -/
noncomputable def v31209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 24 ⟨7, 48125, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31210. -/
noncomputable def v31210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 25 ⟨7, 48125, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31211. -/
noncomputable def v31211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 26 ⟨7, 48125, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31212. -/
noncomputable def v31212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 27 ⟨7, 48125, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31213. -/
noncomputable def v31213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 28 ⟨7, 48125, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31214. -/
noncomputable def v31214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 29 ⟨7, 48125, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31215. -/
noncomputable def v31215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 30 ⟨7, 48125, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31216. -/
noncomputable def v31216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 31 ⟨7, 48125, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31217. -/
noncomputable def v31217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 32 ⟨7, 48125, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31218. -/
noncomputable def v31218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 33 ⟨7, 48125, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31219. -/
noncomputable def v31219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 34 ⟨7, 48125, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31220. -/
noncomputable def v31220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 35 ⟨7, 48125, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31221. -/
noncomputable def v31221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 36 ⟨7, 48125, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31222. -/
noncomputable def v31222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 37 ⟨7, 48125, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31223. -/
noncomputable def v31223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 38 ⟨7, 48125, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31224. -/
noncomputable def v31224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 39 ⟨7, 48125, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31225. -/
noncomputable def v31225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 40 ⟨7, 48125, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31226. -/
noncomputable def v31226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 41 ⟨7, 48125, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31227. -/
noncomputable def v31227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 42 ⟨7, 48125, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31228. -/
noncomputable def v31228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 43 ⟨7, 48125, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31229. -/
noncomputable def v31229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 44 ⟨7, 48125, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31230. -/
noncomputable def v31230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 45 ⟨7, 48125, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31231. -/
noncomputable def v31231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 46 ⟨7, 48125, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31232. -/
noncomputable def v31232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 47 ⟨7, 48125, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31233. -/
noncomputable def v31233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 48 ⟨7, 48125, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31234. -/
noncomputable def v31234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 49 ⟨7, 48125, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31235. -/
noncomputable def v31235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 50 ⟨7, 48125, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31236. -/
noncomputable def v31236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 51 ⟨7, 48125, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31237. -/
noncomputable def v31237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 52 ⟨7, 48125, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31238. -/
noncomputable def v31238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 53 ⟨7, 48125, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31239. -/
noncomputable def v31239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 54 ⟨7, 48125, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31240. -/
noncomputable def v31240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 55 ⟨7, 48125, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31241. -/
noncomputable def v31241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 56 ⟨7, 48125, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31242. -/
noncomputable def v31242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 57 ⟨7, 48125, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31243. -/
noncomputable def v31243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 58 ⟨7, 48125, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31244. -/
noncomputable def v31244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 59 ⟨7, 48125, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31245. -/
noncomputable def v31245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48125 group7_48125_valid 60 ⟨7, 48125, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48127. -/
noncomputable def group7Mask48127 : List PatternKey := [⟨7, 48127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48127, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48127, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127,
    0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 0, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 0, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48127, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48127, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 2, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48127, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48127, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127,
    2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 4, 4,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 4, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48127, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48127, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 48127, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48127, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127,
    6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 6, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 7, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48127, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48127, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 7, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48127, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48127, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127,
    9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_48127_valid : ∀ k ∈ group7Mask48127, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48127 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 31246. -/
noncomputable def v31246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 0 ⟨7, 48127, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31247. -/
noncomputable def v31247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 1 ⟨7, 48127, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31248. -/
noncomputable def v31248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 2 ⟨7, 48127, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31249. -/
noncomputable def v31249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 3 ⟨7, 48127, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31250. -/
noncomputable def v31250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 4 ⟨7, 48127, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31251. -/
noncomputable def v31251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 5 ⟨7, 48127, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31252. -/
noncomputable def v31252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 6 ⟨7, 48127, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31253. -/
noncomputable def v31253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 7 ⟨7, 48127, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31254. -/
noncomputable def v31254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 8 ⟨7, 48127, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31255. -/
noncomputable def v31255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 9 ⟨7, 48127, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31256. -/
noncomputable def v31256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 10 ⟨7, 48127, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31257. -/
noncomputable def v31257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 11 ⟨7, 48127, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31258. -/
noncomputable def v31258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 12 ⟨7, 48127, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31259. -/
noncomputable def v31259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 13 ⟨7, 48127, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31260. -/
noncomputable def v31260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 14 ⟨7, 48127, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31261. -/
noncomputable def v31261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 15 ⟨7, 48127, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31262. -/
noncomputable def v31262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 16 ⟨7, 48127, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31263. -/
noncomputable def v31263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 17 ⟨7, 48127, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31264. -/
noncomputable def v31264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 18 ⟨7, 48127, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31265. -/
noncomputable def v31265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 19 ⟨7, 48127, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31266. -/
noncomputable def v31266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 20 ⟨7, 48127, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31267. -/
noncomputable def v31267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 21 ⟨7, 48127, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31268. -/
noncomputable def v31268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 22 ⟨7, 48127, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31269. -/
noncomputable def v31269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 23 ⟨7, 48127, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31270. -/
noncomputable def v31270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 24 ⟨7, 48127, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31271. -/
noncomputable def v31271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 25 ⟨7, 48127, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31272. -/
noncomputable def v31272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 26 ⟨7, 48127, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31273. -/
noncomputable def v31273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 27 ⟨7, 48127, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31274. -/
noncomputable def v31274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 28 ⟨7, 48127, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31275. -/
noncomputable def v31275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 29 ⟨7, 48127, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31276. -/
noncomputable def v31276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 30 ⟨7, 48127, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31277. -/
noncomputable def v31277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 31 ⟨7, 48127, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31278. -/
noncomputable def v31278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 32 ⟨7, 48127, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31279. -/
noncomputable def v31279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 33 ⟨7, 48127, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31280. -/
noncomputable def v31280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 34 ⟨7, 48127, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31281. -/
noncomputable def v31281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 35 ⟨7, 48127, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31282. -/
noncomputable def v31282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 36 ⟨7, 48127, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31283. -/
noncomputable def v31283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 37 ⟨7, 48127, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31284. -/
noncomputable def v31284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 38 ⟨7, 48127, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31285. -/
noncomputable def v31285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 39 ⟨7, 48127, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31286. -/
noncomputable def v31286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 40 ⟨7, 48127, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31287. -/
noncomputable def v31287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 41 ⟨7, 48127, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31288. -/
noncomputable def v31288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 42 ⟨7, 48127, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31289. -/
noncomputable def v31289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 43 ⟨7, 48127, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31290. -/
noncomputable def v31290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 44 ⟨7, 48127, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31291. -/
noncomputable def v31291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48127 group7_48127_valid 45 ⟨7, 48127, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48560. -/
noncomputable def group7Mask48560 : List PatternKey := [⟨7, 48560, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48560, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48560, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48560, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48560, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48560,
    4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48560, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48560, 7, 7,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48560, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48560, 7, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48560, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48560, 7, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48560, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48560, 7, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48560, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48560, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 48560, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48560, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_48560_valid : ∀ k ∈ group7Mask48560, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48560 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 31292. -/
noncomputable def v31292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48560 group7_48560_valid 0 ⟨7, 48560, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31293. -/
noncomputable def v31293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48560 group7_48560_valid 1 ⟨7, 48560, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31294. -/
noncomputable def v31294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48560 group7_48560_valid 2 ⟨7, 48560, 4, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31295. -/
noncomputable def v31295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48560 group7_48560_valid 3 ⟨7, 48560, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31296. -/
noncomputable def v31296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48560 group7_48560_valid 4 ⟨7, 48560, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31297. -/
noncomputable def v31297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48560 group7_48560_valid 5 ⟨7, 48560, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31298. -/
noncomputable def v31298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48560 group7_48560_valid 6 ⟨7, 48560, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31299. -/
noncomputable def v31299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48560 group7_48560_valid 7 ⟨7, 48560, 7, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31300. -/
noncomputable def v31300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48560 group7_48560_valid 8 ⟨7, 48560, 7, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31301. -/
noncomputable def v31301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48560 group7_48560_valid 9 ⟨7, 48560, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31302. -/
noncomputable def v31302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48560 group7_48560_valid 10 ⟨7, 48560, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31303. -/
noncomputable def v31303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48560 group7_48560_valid 11 ⟨7, 48560, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31304. -/
noncomputable def v31304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48560 group7_48560_valid 12 ⟨7, 48560, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31305. -/
noncomputable def v31305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48560 group7_48560_valid 13 ⟨7, 48560, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31306. -/
noncomputable def v31306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48560 group7_48560_valid 14 ⟨7, 48560, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31307. -/
noncomputable def v31307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48560 group7_48560_valid 15 ⟨7, 48560, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31308. -/
noncomputable def v31308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48560 group7_48560_valid 16 ⟨7, 48560, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31309. -/
noncomputable def v31309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48560 group7_48560_valid 17 ⟨7, 48560, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48561. -/
noncomputable def group7Mask48561 : List PatternKey := [⟨7, 48561, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48561, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48561, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561,
    0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 0, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 4, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48561, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48561, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 4, 13, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48561, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48561, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48561, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561,
    5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 7, 8,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 7, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 7, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48561, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48561, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 10, 13, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 48561, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 48561, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48561, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48561, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_48561_valid : ∀ k ∈ group7Mask48561, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48561 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 31310. -/
noncomputable def v31310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 0 ⟨7, 48561, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31311. -/
noncomputable def v31311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 1 ⟨7, 48561, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31312. -/
noncomputable def v31312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 2 ⟨7, 48561, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31313. -/
noncomputable def v31313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 3 ⟨7, 48561, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31314. -/
noncomputable def v31314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 4 ⟨7, 48561, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31315. -/
noncomputable def v31315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 5 ⟨7, 48561, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31316. -/
noncomputable def v31316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 6 ⟨7, 48561, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31317. -/
noncomputable def v31317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 7 ⟨7, 48561, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31318. -/
noncomputable def v31318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 8 ⟨7, 48561, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31319. -/
noncomputable def v31319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 9 ⟨7, 48561, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31320. -/
noncomputable def v31320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 10 ⟨7, 48561, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31321. -/
noncomputable def v31321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 11 ⟨7, 48561, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31322. -/
noncomputable def v31322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 12 ⟨7, 48561, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31323. -/
noncomputable def v31323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 13 ⟨7, 48561, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31324. -/
noncomputable def v31324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 14 ⟨7, 48561, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31325. -/
noncomputable def v31325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 15 ⟨7, 48561, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31326. -/
noncomputable def v31326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 16 ⟨7, 48561, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31327. -/
noncomputable def v31327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 17 ⟨7, 48561, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31328. -/
noncomputable def v31328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 18 ⟨7, 48561, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31329. -/
noncomputable def v31329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 19 ⟨7, 48561, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31330. -/
noncomputable def v31330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 20 ⟨7, 48561, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31331. -/
noncomputable def v31331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 21 ⟨7, 48561, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31332. -/
noncomputable def v31332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 22 ⟨7, 48561, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31333. -/
noncomputable def v31333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 23 ⟨7, 48561, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31334. -/
noncomputable def v31334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 24 ⟨7, 48561, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31335. -/
noncomputable def v31335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 25 ⟨7, 48561, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31336. -/
noncomputable def v31336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 26 ⟨7, 48561, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31337. -/
noncomputable def v31337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 27 ⟨7, 48561, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31338. -/
noncomputable def v31338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 28 ⟨7, 48561, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31339. -/
noncomputable def v31339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 29 ⟨7, 48561, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31340. -/
noncomputable def v31340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 30 ⟨7, 48561, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31341. -/
noncomputable def v31341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 31 ⟨7, 48561, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31342. -/
noncomputable def v31342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 32 ⟨7, 48561, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31343. -/
noncomputable def v31343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 33 ⟨7, 48561, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31344. -/
noncomputable def v31344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 34 ⟨7, 48561, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31345. -/
noncomputable def v31345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 35 ⟨7, 48561, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31346. -/
noncomputable def v31346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 36 ⟨7, 48561, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31347. -/
noncomputable def v31347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 37 ⟨7, 48561, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31348. -/
noncomputable def v31348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48561 group7_48561_valid 38 ⟨7, 48561, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48563. -/
noncomputable def group7Mask48563 : List PatternKey := [⟨7, 48563, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48563, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48563, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48563, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48563, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48563,
    0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48563, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48563, 0, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48563, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48563, 4, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48563, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48563, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48563, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48563, 4, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48563, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48563, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48563, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48563, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48563,
    7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48563, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48563, 7, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48563, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48563, 7, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48563, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48563, 10, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48563, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48563, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩]
theorem group7_48563_valid : ∀ k ∈ group7Mask48563, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48563 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 31349. -/
noncomputable def v31349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48563 group7_48563_valid 0 ⟨7, 48563, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31350. -/
noncomputable def v31350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48563 group7_48563_valid 1 ⟨7, 48563, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31351. -/
noncomputable def v31351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48563 group7_48563_valid 2 ⟨7, 48563, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31352. -/
noncomputable def v31352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48563 group7_48563_valid 3 ⟨7, 48563, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31353. -/
noncomputable def v31353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48563 group7_48563_valid 4 ⟨7, 48563, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31354. -/
noncomputable def v31354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48563 group7_48563_valid 5 ⟨7, 48563, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31355. -/
noncomputable def v31355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48563 group7_48563_valid 6 ⟨7, 48563, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31356. -/
noncomputable def v31356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48563 group7_48563_valid 7 ⟨7, 48563, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31357. -/
noncomputable def v31357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48563 group7_48563_valid 8 ⟨7, 48563, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31358. -/
noncomputable def v31358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48563 group7_48563_valid 9 ⟨7, 48563, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31359. -/
noncomputable def v31359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48563 group7_48563_valid 10 ⟨7, 48563, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31360. -/
noncomputable def v31360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48563 group7_48563_valid 11 ⟨7, 48563, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31361. -/
noncomputable def v31361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48563 group7_48563_valid 12 ⟨7, 48563, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31362. -/
noncomputable def v31362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48563 group7_48563_valid 13 ⟨7, 48563, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31363. -/
noncomputable def v31363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48563 group7_48563_valid 14 ⟨7, 48563, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31364. -/
noncomputable def v31364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48563 group7_48563_valid 15 ⟨7, 48563, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31365. -/
noncomputable def v31365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48563 group7_48563_valid 16 ⟨7, 48563, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31366. -/
noncomputable def v31366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48563 group7_48563_valid 17 ⟨7, 48563, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31367. -/
noncomputable def v31367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48563 group7_48563_valid 18 ⟨7, 48563, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31368. -/
noncomputable def v31368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48563 group7_48563_valid 19 ⟨7, 48563, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31369. -/
noncomputable def v31369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48563 group7_48563_valid 20 ⟨7, 48563, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31370. -/
noncomputable def v31370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48563 group7_48563_valid 21 ⟨7, 48563, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31371. -/
noncomputable def v31371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48563 group7_48563_valid 22 ⟨7, 48563, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31372. -/
noncomputable def v31372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48563 group7_48563_valid 23 ⟨7, 48563, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31373. -/
noncomputable def v31373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48563 group7_48563_valid 24 ⟨7, 48563, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31374. -/
noncomputable def v31374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48563 group7_48563_valid 25 ⟨7, 48563, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31375. -/
noncomputable def v31375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48563 group7_48563_valid 26 ⟨7, 48563, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48564. -/
noncomputable def group7Mask48564 : List PatternKey := [⟨7, 48564, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48564, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48564, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564,
    2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 4, 5,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 4, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48564, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48564, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 4, 13, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48564, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48564, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48564, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564,
    7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 8, 8,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 8, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 8, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48564, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48564, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩]
theorem group7_48564_valid : ∀ k ∈ group7Mask48564, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48564 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 31376. -/
noncomputable def v31376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48564 group7_48564_valid 0 ⟨7, 48564, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31377. -/
noncomputable def v31377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48564 group7_48564_valid 1 ⟨7, 48564, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31378. -/
noncomputable def v31378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48564 group7_48564_valid 2 ⟨7, 48564, 2, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31379. -/
noncomputable def v31379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48564 group7_48564_valid 3 ⟨7, 48564, 2, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31380. -/
noncomputable def v31380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48564 group7_48564_valid 4 ⟨7, 48564, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31381. -/
noncomputable def v31381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48564 group7_48564_valid 5 ⟨7, 48564, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31382. -/
noncomputable def v31382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48564 group7_48564_valid 6 ⟨7, 48564, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31383. -/
noncomputable def v31383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48564 group7_48564_valid 7 ⟨7, 48564, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31384. -/
noncomputable def v31384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48564 group7_48564_valid 8 ⟨7, 48564, 4, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31385. -/
noncomputable def v31385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48564 group7_48564_valid 9 ⟨7, 48564, 4, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31386. -/
noncomputable def v31386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48564 group7_48564_valid 10 ⟨7, 48564, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31387. -/
noncomputable def v31387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48564 group7_48564_valid 11 ⟨7, 48564, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31388. -/
noncomputable def v31388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48564 group7_48564_valid 12 ⟨7, 48564, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31389. -/
noncomputable def v31389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48564 group7_48564_valid 13 ⟨7, 48564, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31390. -/
noncomputable def v31390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48564 group7_48564_valid 14 ⟨7, 48564, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31391. -/
noncomputable def v31391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48564 group7_48564_valid 15 ⟨7, 48564, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31392. -/
noncomputable def v31392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48564 group7_48564_valid 16 ⟨7, 48564, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31393. -/
noncomputable def v31393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48564 group7_48564_valid 17 ⟨7, 48564, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31394. -/
noncomputable def v31394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48564 group7_48564_valid 18 ⟨7, 48564, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31395. -/
noncomputable def v31395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48564 group7_48564_valid 19 ⟨7, 48564, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31396. -/
noncomputable def v31396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48564 group7_48564_valid 20 ⟨7, 48564, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31397. -/
noncomputable def v31397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48564 group7_48564_valid 21 ⟨7, 48564, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31398. -/
noncomputable def v31398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48564 group7_48564_valid 22 ⟨7, 48564, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31399. -/
noncomputable def v31399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48564 group7_48564_valid 23 ⟨7, 48564, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31400. -/
noncomputable def v31400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48564 group7_48564_valid 24 ⟨7, 48564, 8, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31401. -/
noncomputable def v31401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48564 group7_48564_valid 25 ⟨7, 48564, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31402. -/
noncomputable def v31402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48564 group7_48564_valid 26 ⟨7, 48564, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31403. -/
noncomputable def v31403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48564 group7_48564_valid 27 ⟨7, 48564, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31404. -/
noncomputable def v31404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48564 group7_48564_valid 28 ⟨7, 48564, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31405. -/
noncomputable def v31405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48564 group7_48564_valid 29 ⟨7, 48564, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31406. -/
noncomputable def v31406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48564 group7_48564_valid 30 ⟨7, 48564, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31407. -/
noncomputable def v31407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 0 ⟨7, 48565, 0, 0, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31408. -/
noncomputable def v31408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 1 ⟨7, 48565, 0, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31409. -/
noncomputable def v31409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 2 ⟨7, 48565, 0, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31410. -/
noncomputable def v31410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 3 ⟨7, 48565, 0, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31411. -/
noncomputable def v31411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 4 ⟨7, 48565, 0, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31412. -/
noncomputable def v31412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 5 ⟨7, 48565, 0, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31413. -/
noncomputable def v31413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 6 ⟨7, 48565, 0, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31414. -/
noncomputable def v31414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 7 ⟨7, 48565, 0, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31415. -/
noncomputable def v31415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 8 ⟨7, 48565, 0, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31416. -/
noncomputable def v31416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 9 ⟨7, 48565, 0, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31417. -/
noncomputable def v31417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 10 ⟨7, 48565, 0, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31418. -/
noncomputable def v31418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 11 ⟨7, 48565, 2, 2, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31419. -/
noncomputable def v31419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 12 ⟨7, 48565, 2, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31420. -/
noncomputable def v31420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 13 ⟨7, 48565, 2, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31421. -/
noncomputable def v31421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 14 ⟨7, 48565, 2, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31422. -/
noncomputable def v31422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 15 ⟨7, 48565, 2, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31423. -/
noncomputable def v31423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 16 ⟨7, 48565, 2, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31424. -/
noncomputable def v31424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 17 ⟨7, 48565, 2, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31425. -/
noncomputable def v31425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 18 ⟨7, 48565, 2, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31426. -/
noncomputable def v31426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 19 ⟨7, 48565, 2, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31427. -/
noncomputable def v31427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 20 ⟨7, 48565, 2, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31428. -/
noncomputable def v31428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 21 ⟨7, 48565, 4, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31429. -/
noncomputable def v31429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 22 ⟨7, 48565, 4, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31430. -/
noncomputable def v31430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 23 ⟨7, 48565, 4, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31431. -/
noncomputable def v31431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 24 ⟨7, 48565, 4, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31432. -/
noncomputable def v31432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 25 ⟨7, 48565, 4, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31433. -/
noncomputable def v31433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 26 ⟨7, 48565, 4, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31434. -/
noncomputable def v31434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 27 ⟨7, 48565, 4, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31435. -/
noncomputable def v31435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 28 ⟨7, 48565, 4, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31436. -/
noncomputable def v31436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 29 ⟨7, 48565, 4, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31437. -/
noncomputable def v31437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 30 ⟨7, 48565, 5, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31438. -/
noncomputable def v31438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 31 ⟨7, 48565, 5, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31439. -/
noncomputable def v31439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 32 ⟨7, 48565, 5, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31440. -/
noncomputable def v31440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 33 ⟨7, 48565, 5, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31441. -/
noncomputable def v31441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 34 ⟨7, 48565, 5, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31442. -/
noncomputable def v31442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 35 ⟨7, 48565, 5, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31443. -/
noncomputable def v31443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 36 ⟨7, 48565, 5, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31444. -/
noncomputable def v31444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 37 ⟨7, 48565, 5, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31445. -/
noncomputable def v31445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 38 ⟨7, 48565, 7, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31446. -/
noncomputable def v31446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 39 ⟨7, 48565, 7, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31447. -/
noncomputable def v31447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 40 ⟨7, 48565, 7, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31448. -/
noncomputable def v31448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 41 ⟨7, 48565, 7, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31449. -/
noncomputable def v31449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 42 ⟨7, 48565, 7, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31450. -/
noncomputable def v31450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 43 ⟨7, 48565, 7, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31451. -/
noncomputable def v31451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 44 ⟨7, 48565, 7, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31452. -/
noncomputable def v31452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 45 ⟨7, 48565, 8, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31453. -/
noncomputable def v31453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 46 ⟨7, 48565, 8, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31454. -/
noncomputable def v31454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 47 ⟨7, 48565, 8, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31455. -/
noncomputable def v31455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 48 ⟨7, 48565, 8, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31456. -/
noncomputable def v31456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 49 ⟨7, 48565, 8, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31457. -/
noncomputable def v31457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 50 ⟨7, 48565, 8, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31458. -/
noncomputable def v31458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 51 ⟨7, 48565, 10, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31459. -/
noncomputable def v31459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 52 ⟨7, 48565, 10, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31460. -/
noncomputable def v31460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 53 ⟨7, 48565, 10, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31461. -/
noncomputable def v31461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 54 ⟨7, 48565, 10, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31462. -/
noncomputable def v31462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 55 ⟨7, 48565, 10, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31463. -/
noncomputable def v31463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 56 ⟨7, 48565, 11, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31464. -/
noncomputable def v31464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 57 ⟨7, 48565, 11, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31465. -/
noncomputable def v31465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 58 ⟨7, 48565, 11, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31466. -/
noncomputable def v31466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 59 ⟨7, 48565, 11, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31467. -/
noncomputable def v31467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 60 ⟨7, 48565, 12, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31468. -/
noncomputable def v31468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 61 ⟨7, 48565, 12, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31469. -/
noncomputable def v31469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 62 ⟨7, 48565, 12, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31470. -/
noncomputable def v31470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 63 ⟨7, 48565, 13, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31471. -/
noncomputable def v31471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 64 ⟨7, 48565, 13, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31472. -/
noncomputable def v31472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565
    EN.Certificate.ReplayTargetKeys.Mask0048565.keys48565_valid 65 ⟨7, 48565, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48567. -/
noncomputable def group7Mask48567 : List PatternKey := [⟨7, 48567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48567, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48567, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567,
    0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 0, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 0, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 0, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48567, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48567, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48567, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567,
    4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 4, 7, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 4, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48567, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48567, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 4, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48567, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48567, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567,
    7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 7, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 8, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48567, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48567, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 10, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48567, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 48567, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_48567_valid : ∀ k ∈ group7Mask48567, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48567 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 31473. -/
noncomputable def v31473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 0 ⟨7, 48567, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31474. -/
noncomputable def v31474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 1 ⟨7, 48567, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31475. -/
noncomputable def v31475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 2 ⟨7, 48567, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31476. -/
noncomputable def v31476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 3 ⟨7, 48567, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31477. -/
noncomputable def v31477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 4 ⟨7, 48567, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31478. -/
noncomputable def v31478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 5 ⟨7, 48567, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31479. -/
noncomputable def v31479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 6 ⟨7, 48567, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31480. -/
noncomputable def v31480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 7 ⟨7, 48567, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31481. -/
noncomputable def v31481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 8 ⟨7, 48567, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31482. -/
noncomputable def v31482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 9 ⟨7, 48567, 0, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31483. -/
noncomputable def v31483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 10 ⟨7, 48567, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31484. -/
noncomputable def v31484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 11 ⟨7, 48567, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31485. -/
noncomputable def v31485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 12 ⟨7, 48567, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31486. -/
noncomputable def v31486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 13 ⟨7, 48567, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31487. -/
noncomputable def v31487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 14 ⟨7, 48567, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31488. -/
noncomputable def v31488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 15 ⟨7, 48567, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31489. -/
noncomputable def v31489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 16 ⟨7, 48567, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31490. -/
noncomputable def v31490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 17 ⟨7, 48567, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31491. -/
noncomputable def v31491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 18 ⟨7, 48567, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31492. -/
noncomputable def v31492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 19 ⟨7, 48567, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31493. -/
noncomputable def v31493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 20 ⟨7, 48567, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31494. -/
noncomputable def v31494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 21 ⟨7, 48567, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31495. -/
noncomputable def v31495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 22 ⟨7, 48567, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31496. -/
noncomputable def v31496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 23 ⟨7, 48567, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31497. -/
noncomputable def v31497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 24 ⟨7, 48567, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31498. -/
noncomputable def v31498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 25 ⟨7, 48567, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31499. -/
noncomputable def v31499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 26 ⟨7, 48567, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31500. -/
noncomputable def v31500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 27 ⟨7, 48567, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31501. -/
noncomputable def v31501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 28 ⟨7, 48567, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31502. -/
noncomputable def v31502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 29 ⟨7, 48567, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31503. -/
noncomputable def v31503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 30 ⟨7, 48567, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31504. -/
noncomputable def v31504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 31 ⟨7, 48567, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31505. -/
noncomputable def v31505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 32 ⟨7, 48567, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31506. -/
noncomputable def v31506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 33 ⟨7, 48567, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31507. -/
noncomputable def v31507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 34 ⟨7, 48567, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31508. -/
noncomputable def v31508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 35 ⟨7, 48567, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31509. -/
noncomputable def v31509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 36 ⟨7, 48567, 8, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31510. -/
noncomputable def v31510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 37 ⟨7, 48567, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31511. -/
noncomputable def v31511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 38 ⟨7, 48567, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31512. -/
noncomputable def v31512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 39 ⟨7, 48567, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31513. -/
noncomputable def v31513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 40 ⟨7, 48567, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31514. -/
noncomputable def v31514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 41 ⟨7, 48567, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31515. -/
noncomputable def v31515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48567 group7_48567_valid 42 ⟨7, 48567, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48572. -/
noncomputable def group7Mask48572 : List PatternKey := [⟨7, 48572, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48572, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48572, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48572, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48572, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48572,
    2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48572, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48572, 4, 4,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48572, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48572, 4, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48572, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48572, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48572, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48572, 4, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48572, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48572, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48572, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48572, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48572,
    7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48572, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48572, 7, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48572, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48572, 10, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48572, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48572, 15, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩]
theorem group7_48572_valid : ∀ k ∈ group7Mask48572, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48572 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 31516. -/
noncomputable def v31516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48572 group7_48572_valid 0 ⟨7, 48572, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31517. -/
noncomputable def v31517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48572 group7_48572_valid 1 ⟨7, 48572, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31518. -/
noncomputable def v31518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48572 group7_48572_valid 2 ⟨7, 48572, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31519. -/
noncomputable def v31519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48572 group7_48572_valid 3 ⟨7, 48572, 2, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31520. -/
noncomputable def v31520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48572 group7_48572_valid 4 ⟨7, 48572, 2, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31521. -/
noncomputable def v31521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48572 group7_48572_valid 5 ⟨7, 48572, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31522. -/
noncomputable def v31522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48572 group7_48572_valid 6 ⟨7, 48572, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31523. -/
noncomputable def v31523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48572 group7_48572_valid 7 ⟨7, 48572, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31524. -/
noncomputable def v31524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48572 group7_48572_valid 8 ⟨7, 48572, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31525. -/
noncomputable def v31525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48572 group7_48572_valid 9 ⟨7, 48572, 4, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31526. -/
noncomputable def v31526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48572 group7_48572_valid 10 ⟨7, 48572, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31527. -/
noncomputable def v31527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48572 group7_48572_valid 11 ⟨7, 48572, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31528. -/
noncomputable def v31528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48572 group7_48572_valid 12 ⟨7, 48572, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31529. -/
noncomputable def v31529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48572 group7_48572_valid 13 ⟨7, 48572, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31530. -/
noncomputable def v31530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48572 group7_48572_valid 14 ⟨7, 48572, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31531. -/
noncomputable def v31531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48572 group7_48572_valid 15 ⟨7, 48572, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31532. -/
noncomputable def v31532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48572 group7_48572_valid 16 ⟨7, 48572, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31533. -/
noncomputable def v31533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48572 group7_48572_valid 17 ⟨7, 48572, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31534. -/
noncomputable def v31534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48572 group7_48572_valid 18 ⟨7, 48572, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31535. -/
noncomputable def v31535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48572 group7_48572_valid 19 ⟨7, 48572, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31536. -/
noncomputable def v31536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48572 group7_48572_valid 20 ⟨7, 48572, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31537. -/
noncomputable def v31537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48572 group7_48572_valid 21 ⟨7, 48572, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31538. -/
noncomputable def v31538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48572 group7_48572_valid 22 ⟨7, 48572, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31539. -/
noncomputable def v31539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48572 group7_48572_valid 23 ⟨7, 48572, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31540. -/
noncomputable def v31540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48572 group7_48572_valid 24 ⟨7, 48572, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48573. -/
noncomputable def group7Mask48573 : List PatternKey := [⟨7, 48573, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48573, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48573, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573,
    0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 0, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 2, 2, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48573, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48573, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 48573, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48573, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573,
    2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 4, 4,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 4, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48573, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48573, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 4, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48573, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48573, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573,
    5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 7, 7,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 7, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48573, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 7, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48573, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 7, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48573, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 48573, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48573, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48573, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48573, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48573, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_48573_valid : ∀ k ∈ group7Mask48573, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48573 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 31541. -/
noncomputable def v31541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 0 ⟨7, 48573, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31542. -/
noncomputable def v31542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 1 ⟨7, 48573, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31543. -/
noncomputable def v31543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 2 ⟨7, 48573, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31544. -/
noncomputable def v31544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 3 ⟨7, 48573, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31545. -/
noncomputable def v31545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 4 ⟨7, 48573, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31546. -/
noncomputable def v31546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 5 ⟨7, 48573, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31547. -/
noncomputable def v31547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 6 ⟨7, 48573, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31548. -/
noncomputable def v31548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 7 ⟨7, 48573, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31549. -/
noncomputable def v31549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 8 ⟨7, 48573, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31550. -/
noncomputable def v31550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 9 ⟨7, 48573, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31551. -/
noncomputable def v31551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 10 ⟨7, 48573, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31552. -/
noncomputable def v31552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 11 ⟨7, 48573, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31553. -/
noncomputable def v31553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 12 ⟨7, 48573, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31554. -/
noncomputable def v31554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 13 ⟨7, 48573, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31555. -/
noncomputable def v31555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 14 ⟨7, 48573, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31556. -/
noncomputable def v31556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 15 ⟨7, 48573, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31557. -/
noncomputable def v31557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 16 ⟨7, 48573, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31558. -/
noncomputable def v31558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 17 ⟨7, 48573, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31559. -/
noncomputable def v31559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 18 ⟨7, 48573, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31560. -/
noncomputable def v31560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 19 ⟨7, 48573, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31561. -/
noncomputable def v31561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 20 ⟨7, 48573, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31562. -/
noncomputable def v31562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 21 ⟨7, 48573, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31563. -/
noncomputable def v31563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 22 ⟨7, 48573, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31564. -/
noncomputable def v31564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 23 ⟨7, 48573, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31565. -/
noncomputable def v31565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 24 ⟨7, 48573, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31566. -/
noncomputable def v31566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 25 ⟨7, 48573, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31567. -/
noncomputable def v31567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 26 ⟨7, 48573, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31568. -/
noncomputable def v31568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 27 ⟨7, 48573, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31569. -/
noncomputable def v31569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 28 ⟨7, 48573, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31570. -/
noncomputable def v31570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 29 ⟨7, 48573, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31571. -/
noncomputable def v31571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 30 ⟨7, 48573, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31572. -/
noncomputable def v31572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 31 ⟨7, 48573, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31573. -/
noncomputable def v31573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 32 ⟨7, 48573, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31574. -/
noncomputable def v31574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 33 ⟨7, 48573, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31575. -/
noncomputable def v31575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 34 ⟨7, 48573, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31576. -/
noncomputable def v31576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 35 ⟨7, 48573, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31577. -/
noncomputable def v31577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 36 ⟨7, 48573, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31578. -/
noncomputable def v31578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 37 ⟨7, 48573, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31579. -/
noncomputable def v31579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 38 ⟨7, 48573, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31580. -/
noncomputable def v31580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 39 ⟨7, 48573, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31581. -/
noncomputable def v31581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 40 ⟨7, 48573, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31582. -/
noncomputable def v31582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 41 ⟨7, 48573, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31583. -/
noncomputable def v31583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 42 ⟨7, 48573, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31584. -/
noncomputable def v31584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 43 ⟨7, 48573, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31585. -/
noncomputable def v31585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 44 ⟨7, 48573, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31586. -/
noncomputable def v31586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 45 ⟨7, 48573, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31587. -/
noncomputable def v31587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 46 ⟨7, 48573, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31588. -/
noncomputable def v31588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 47 ⟨7, 48573, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31589. -/
noncomputable def v31589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 48 ⟨7, 48573, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31590. -/
noncomputable def v31590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 49 ⟨7, 48573, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31591. -/
noncomputable def v31591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48573 group7_48573_valid 50 ⟨7, 48573, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48575. -/
noncomputable def group7Mask48575 : List PatternKey := [⟨7, 48575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48575, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48575, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48575, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48575, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48575,
    0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48575, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48575, 0, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48575, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48575, 0, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48575, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48575, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48575, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48575, 2, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48575, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48575, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48575, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48575, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48575,
    4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48575, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48575, 4, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48575, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48575, 4, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48575, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48575, 7, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48575, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48575, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48575, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48575, 7, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48575, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48575, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48575, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48575, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48575, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48575, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_48575_valid : ∀ k ∈ group7Mask48575, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48575 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 31592. -/
noncomputable def v31592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 0 ⟨7, 48575, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31593. -/
noncomputable def v31593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 1 ⟨7, 48575, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31594. -/
noncomputable def v31594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 2 ⟨7, 48575, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31595. -/
noncomputable def v31595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 3 ⟨7, 48575, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31596. -/
noncomputable def v31596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 4 ⟨7, 48575, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31597. -/
noncomputable def v31597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 5 ⟨7, 48575, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31598. -/
noncomputable def v31598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 6 ⟨7, 48575, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31599. -/
noncomputable def v31599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 7 ⟨7, 48575, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31600. -/
noncomputable def v31600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 8 ⟨7, 48575, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31601. -/
noncomputable def v31601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 9 ⟨7, 48575, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31602. -/
noncomputable def v31602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 10 ⟨7, 48575, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31603. -/
noncomputable def v31603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 11 ⟨7, 48575, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31604. -/
noncomputable def v31604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 12 ⟨7, 48575, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31605. -/
noncomputable def v31605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 13 ⟨7, 48575, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31606. -/
noncomputable def v31606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 14 ⟨7, 48575, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31607. -/
noncomputable def v31607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 15 ⟨7, 48575, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31608. -/
noncomputable def v31608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 16 ⟨7, 48575, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31609. -/
noncomputable def v31609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 17 ⟨7, 48575, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31610. -/
noncomputable def v31610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 18 ⟨7, 48575, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31611. -/
noncomputable def v31611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 19 ⟨7, 48575, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31612. -/
noncomputable def v31612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 20 ⟨7, 48575, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31613. -/
noncomputable def v31613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 21 ⟨7, 48575, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31614. -/
noncomputable def v31614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 22 ⟨7, 48575, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31615. -/
noncomputable def v31615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 23 ⟨7, 48575, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31616. -/
noncomputable def v31616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 24 ⟨7, 48575, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31617. -/
noncomputable def v31617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 25 ⟨7, 48575, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31618. -/
noncomputable def v31618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 26 ⟨7, 48575, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31619. -/
noncomputable def v31619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 27 ⟨7, 48575, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31620. -/
noncomputable def v31620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 28 ⟨7, 48575, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31621. -/
noncomputable def v31621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 29 ⟨7, 48575, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31622. -/
noncomputable def v31622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 30 ⟨7, 48575, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31623. -/
noncomputable def v31623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 31 ⟨7, 48575, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31624. -/
noncomputable def v31624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 32 ⟨7, 48575, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31625. -/
noncomputable def v31625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 33 ⟨7, 48575, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31626. -/
noncomputable def v31626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48575 group7_48575_valid 34 ⟨7, 48575, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48624. -/
noncomputable def group7Mask48624 : List PatternKey := [⟨7, 48624, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48624, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48624, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48624, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48624, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48624,
    4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48624, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48624, 4, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48624, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48624, 6, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48624, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48624, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48624, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48624, 7, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48624, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48624, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48624, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48624, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48624,
    7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48624, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48624, 10,
    13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48624, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48624, 15, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_48624_valid : ∀ k ∈ group7Mask48624, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48624 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 31627. -/
noncomputable def v31627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48624 group7_48624_valid 0 ⟨7, 48624, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31628. -/
noncomputable def v31628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48624 group7_48624_valid 1 ⟨7, 48624, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31629. -/
noncomputable def v31629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48624 group7_48624_valid 2 ⟨7, 48624, 4, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31630. -/
noncomputable def v31630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48624 group7_48624_valid 3 ⟨7, 48624, 4, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31631. -/
noncomputable def v31631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48624 group7_48624_valid 4 ⟨7, 48624, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31632. -/
noncomputable def v31632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48624 group7_48624_valid 5 ⟨7, 48624, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31633. -/
noncomputable def v31633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48624 group7_48624_valid 6 ⟨7, 48624, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31634. -/
noncomputable def v31634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48624 group7_48624_valid 7 ⟨7, 48624, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31635. -/
noncomputable def v31635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48624 group7_48624_valid 8 ⟨7, 48624, 6, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31636. -/
noncomputable def v31636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48624 group7_48624_valid 9 ⟨7, 48624, 6, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31637. -/
noncomputable def v31637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48624 group7_48624_valid 10 ⟨7, 48624, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31638. -/
noncomputable def v31638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48624 group7_48624_valid 11 ⟨7, 48624, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31639. -/
noncomputable def v31639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48624 group7_48624_valid 12 ⟨7, 48624, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31640. -/
noncomputable def v31640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48624 group7_48624_valid 13 ⟨7, 48624, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31641. -/
noncomputable def v31641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48624 group7_48624_valid 14 ⟨7, 48624, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31642. -/
noncomputable def v31642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48624 group7_48624_valid 15 ⟨7, 48624, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31643. -/
noncomputable def v31643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48624 group7_48624_valid 16 ⟨7, 48624, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31644. -/
noncomputable def v31644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48624 group7_48624_valid 17 ⟨7, 48624, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31645. -/
noncomputable def v31645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48624 group7_48624_valid 18 ⟨7, 48624, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31646. -/
noncomputable def v31646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48624 group7_48624_valid 19 ⟨7, 48624, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31647. -/
noncomputable def v31647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48624 group7_48624_valid 20 ⟨7, 48624, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31648. -/
noncomputable def v31648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48624 group7_48624_valid 21 ⟨7, 48624, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31649. -/
noncomputable def v31649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48624 group7_48624_valid 22 ⟨7, 48624, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48625. -/
noncomputable def group7Mask48625 : List PatternKey := [⟨7, 48625, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48625, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48625, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625,
    0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 0, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 4, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48625, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48625, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 48625, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48625, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625,
    5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 5, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 5, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 6, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48625, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48625, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 6, 13, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48625, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48625, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625,
    7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 7, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 10, 10, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 10, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48625, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 11, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48625, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48625, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48625, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0
    ]⟩]
theorem group7_48625_valid : ∀ k ∈ group7Mask48625, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48625 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 31650. -/
noncomputable def v31650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 0 ⟨7, 48625, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31651. -/
noncomputable def v31651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 1 ⟨7, 48625, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31652. -/
noncomputable def v31652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 2 ⟨7, 48625, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31653. -/
noncomputable def v31653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 3 ⟨7, 48625, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31654. -/
noncomputable def v31654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 4 ⟨7, 48625, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31655. -/
noncomputable def v31655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 5 ⟨7, 48625, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31656. -/
noncomputable def v31656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 6 ⟨7, 48625, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31657. -/
noncomputable def v31657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 7 ⟨7, 48625, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31658. -/
noncomputable def v31658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 8 ⟨7, 48625, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31659. -/
noncomputable def v31659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 9 ⟨7, 48625, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31660. -/
noncomputable def v31660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 10 ⟨7, 48625, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31661. -/
noncomputable def v31661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 11 ⟨7, 48625, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31662. -/
noncomputable def v31662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 12 ⟨7, 48625, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31663. -/
noncomputable def v31663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 13 ⟨7, 48625, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31664. -/
noncomputable def v31664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 14 ⟨7, 48625, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31665. -/
noncomputable def v31665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 15 ⟨7, 48625, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31666. -/
noncomputable def v31666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 16 ⟨7, 48625, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31667. -/
noncomputable def v31667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 17 ⟨7, 48625, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31668. -/
noncomputable def v31668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 18 ⟨7, 48625, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31669. -/
noncomputable def v31669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 19 ⟨7, 48625, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31670. -/
noncomputable def v31670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 20 ⟨7, 48625, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31671. -/
noncomputable def v31671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 21 ⟨7, 48625, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31672. -/
noncomputable def v31672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 22 ⟨7, 48625, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31673. -/
noncomputable def v31673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 23 ⟨7, 48625, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31674. -/
noncomputable def v31674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 24 ⟨7, 48625, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31675. -/
noncomputable def v31675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 25 ⟨7, 48625, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31676. -/
noncomputable def v31676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 26 ⟨7, 48625, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31677. -/
noncomputable def v31677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 27 ⟨7, 48625, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31678. -/
noncomputable def v31678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 28 ⟨7, 48625, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31679. -/
noncomputable def v31679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 29 ⟨7, 48625, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31680. -/
noncomputable def v31680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 30 ⟨7, 48625, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31681. -/
noncomputable def v31681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 31 ⟨7, 48625, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31682. -/
noncomputable def v31682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 32 ⟨7, 48625, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31683. -/
noncomputable def v31683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 33 ⟨7, 48625, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31684. -/
noncomputable def v31684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 34 ⟨7, 48625, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31685. -/
noncomputable def v31685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 35 ⟨7, 48625, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31686. -/
noncomputable def v31686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 36 ⟨7, 48625, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31687. -/
noncomputable def v31687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 37 ⟨7, 48625, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31688. -/
noncomputable def v31688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 38 ⟨7, 48625, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31689. -/
noncomputable def v31689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 39 ⟨7, 48625, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31690. -/
noncomputable def v31690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 40 ⟨7, 48625, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31691. -/
noncomputable def v31691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 41 ⟨7, 48625, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31692. -/
noncomputable def v31692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 42 ⟨7, 48625, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31693. -/
noncomputable def v31693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 43 ⟨7, 48625, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31694. -/
noncomputable def v31694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 44 ⟨7, 48625, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31695. -/
noncomputable def v31695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 45 ⟨7, 48625, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31696. -/
noncomputable def v31696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 46 ⟨7, 48625, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31697. -/
noncomputable def v31697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48625 group7_48625_valid 47 ⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48627. -/
noncomputable def group7Mask48627 : List PatternKey := [⟨7, 48627, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48627, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48627, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627,
    0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 0, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 0, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48627, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 4, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48627, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48627, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627,
    6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 6, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 7, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48627, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48627, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48627, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48627, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48627, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_48627_valid : ∀ k ∈ group7Mask48627, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48627 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 31698. -/
noncomputable def v31698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 0 ⟨7, 48627, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31699. -/
noncomputable def v31699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 1 ⟨7, 48627, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31700. -/
noncomputable def v31700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 2 ⟨7, 48627, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31701. -/
noncomputable def v31701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 3 ⟨7, 48627, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31702. -/
noncomputable def v31702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 4 ⟨7, 48627, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31703. -/
noncomputable def v31703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 5 ⟨7, 48627, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31704. -/
noncomputable def v31704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 6 ⟨7, 48627, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31705. -/
noncomputable def v31705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 7 ⟨7, 48627, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31706. -/
noncomputable def v31706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 8 ⟨7, 48627, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31707. -/
noncomputable def v31707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 9 ⟨7, 48627, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31708. -/
noncomputable def v31708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 10 ⟨7, 48627, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31709. -/
noncomputable def v31709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 11 ⟨7, 48627, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31710. -/
noncomputable def v31710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 12 ⟨7, 48627, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31711. -/
noncomputable def v31711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 13 ⟨7, 48627, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31712. -/
noncomputable def v31712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 14 ⟨7, 48627, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31713. -/
noncomputable def v31713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 15 ⟨7, 48627, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31714. -/
noncomputable def v31714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 16 ⟨7, 48627, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31715. -/
noncomputable def v31715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 17 ⟨7, 48627, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31716. -/
noncomputable def v31716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 18 ⟨7, 48627, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31717. -/
noncomputable def v31717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 19 ⟨7, 48627, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31718. -/
noncomputable def v31718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 20 ⟨7, 48627, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31719. -/
noncomputable def v31719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 21 ⟨7, 48627, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31720. -/
noncomputable def v31720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 22 ⟨7, 48627, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31721. -/
noncomputable def v31721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 23 ⟨7, 48627, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31722. -/
noncomputable def v31722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 24 ⟨7, 48627, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31723. -/
noncomputable def v31723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 25 ⟨7, 48627, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31724. -/
noncomputable def v31724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 26 ⟨7, 48627, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31725. -/
noncomputable def v31725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 27 ⟨7, 48627, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31726. -/
noncomputable def v31726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 28 ⟨7, 48627, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31727. -/
noncomputable def v31727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 29 ⟨7, 48627, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31728. -/
noncomputable def v31728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 30 ⟨7, 48627, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31729. -/
noncomputable def v31729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 31 ⟨7, 48627, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31730. -/
noncomputable def v31730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48627 group7_48627_valid 32 ⟨7, 48627, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48628. -/
noncomputable def group7Mask48628 : List PatternKey := [⟨7, 48628, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48628, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48628, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48628, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48628, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48628,
    2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48628, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48628, 4, 4,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48628, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48628, 4, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48628, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48628, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48628, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48628, 4, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48628, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48628, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48628, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48628, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48628,
    6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48628, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48628, 6, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48628, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48628, 7, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48628, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48628, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48628, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48628, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48628, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48628, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48628, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48628, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48628, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48628, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48628,
    8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48628, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48628, 10,
    13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48628, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48628, 15, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_48628_valid : ∀ k ∈ group7Mask48628, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48628 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 31731. -/
noncomputable def v31731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 0 ⟨7, 48628, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31732. -/
noncomputable def v31732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 1 ⟨7, 48628, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31733. -/
noncomputable def v31733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 2 ⟨7, 48628, 2, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31734. -/
noncomputable def v31734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 3 ⟨7, 48628, 2, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31735. -/
noncomputable def v31735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 4 ⟨7, 48628, 2, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31736. -/
noncomputable def v31736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 5 ⟨7, 48628, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31737. -/
noncomputable def v31737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 6 ⟨7, 48628, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31738. -/
noncomputable def v31738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 7 ⟨7, 48628, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31739. -/
noncomputable def v31739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 8 ⟨7, 48628, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31740. -/
noncomputable def v31740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 9 ⟨7, 48628, 4, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31741. -/
noncomputable def v31741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 10 ⟨7, 48628, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31742. -/
noncomputable def v31742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 11 ⟨7, 48628, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31743. -/
noncomputable def v31743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 12 ⟨7, 48628, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31744. -/
noncomputable def v31744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 13 ⟨7, 48628, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31745. -/
noncomputable def v31745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 14 ⟨7, 48628, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31746. -/
noncomputable def v31746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 15 ⟨7, 48628, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31747. -/
noncomputable def v31747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 16 ⟨7, 48628, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31748. -/
noncomputable def v31748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 17 ⟨7, 48628, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31749. -/
noncomputable def v31749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 18 ⟨7, 48628, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31750. -/
noncomputable def v31750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 19 ⟨7, 48628, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31751. -/
noncomputable def v31751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 20 ⟨7, 48628, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31752. -/
noncomputable def v31752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 21 ⟨7, 48628, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31753. -/
noncomputable def v31753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 22 ⟨7, 48628, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31754. -/
noncomputable def v31754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 23 ⟨7, 48628, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31755. -/
noncomputable def v31755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 24 ⟨7, 48628, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31756. -/
noncomputable def v31756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 25 ⟨7, 48628, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31757. -/
noncomputable def v31757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 26 ⟨7, 48628, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31758. -/
noncomputable def v31758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 27 ⟨7, 48628, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31759. -/
noncomputable def v31759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 28 ⟨7, 48628, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31760. -/
noncomputable def v31760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 29 ⟨7, 48628, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31761. -/
noncomputable def v31761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 30 ⟨7, 48628, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31762. -/
noncomputable def v31762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 31 ⟨7, 48628, 8, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31763. -/
noncomputable def v31763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 32 ⟨7, 48628, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31764. -/
noncomputable def v31764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 33 ⟨7, 48628, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31765. -/
noncomputable def v31765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 34 ⟨7, 48628, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31766. -/
noncomputable def v31766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 35 ⟨7, 48628, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31767. -/
noncomputable def v31767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 36 ⟨7, 48628, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31768. -/
noncomputable def v31768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48628 group7_48628_valid 37 ⟨7, 48628, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48629. -/
noncomputable def group7Mask48629 : List PatternKey := [⟨7, 48629, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48629, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48629, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629,
    0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 0, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 0, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 0, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48629, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48629, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48629, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629,
    2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 2, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 2, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48629, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 4, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48629, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48629, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629,
    4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 5, 5,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 5, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48629, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48629, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 5, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48629, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48629, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48629, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629,
    6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 6, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 7, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48629, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48629, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48629, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48629, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48629, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629,
    8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 10,
    10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 10, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 10, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 11, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48629, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 11, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48629, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48629, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48629, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0
    ]⟩]
theorem group7_48629_valid : ∀ k ∈ group7Mask48629, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48629 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 31769. -/
noncomputable def v31769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 0 ⟨7, 48629, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31770. -/
noncomputable def v31770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 1 ⟨7, 48629, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31771. -/
noncomputable def v31771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 2 ⟨7, 48629, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31772. -/
noncomputable def v31772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 3 ⟨7, 48629, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31773. -/
noncomputable def v31773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 4 ⟨7, 48629, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31774. -/
noncomputable def v31774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 5 ⟨7, 48629, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31775. -/
noncomputable def v31775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 6 ⟨7, 48629, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31776. -/
noncomputable def v31776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 7 ⟨7, 48629, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31777. -/
noncomputable def v31777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 8 ⟨7, 48629, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31778. -/
noncomputable def v31778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 9 ⟨7, 48629, 0, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31779. -/
noncomputable def v31779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 10 ⟨7, 48629, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31780. -/
noncomputable def v31780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 11 ⟨7, 48629, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31781. -/
noncomputable def v31781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 12 ⟨7, 48629, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31782. -/
noncomputable def v31782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 13 ⟨7, 48629, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31783. -/
noncomputable def v31783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 14 ⟨7, 48629, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31784. -/
noncomputable def v31784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 15 ⟨7, 48629, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31785. -/
noncomputable def v31785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 16 ⟨7, 48629, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31786. -/
noncomputable def v31786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 17 ⟨7, 48629, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31787. -/
noncomputable def v31787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 18 ⟨7, 48629, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31788. -/
noncomputable def v31788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 19 ⟨7, 48629, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31789. -/
noncomputable def v31789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 20 ⟨7, 48629, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31790. -/
noncomputable def v31790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 21 ⟨7, 48629, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31791. -/
noncomputable def v31791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 22 ⟨7, 48629, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31792. -/
noncomputable def v31792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 23 ⟨7, 48629, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31793. -/
noncomputable def v31793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 24 ⟨7, 48629, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31794. -/
noncomputable def v31794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 25 ⟨7, 48629, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31795. -/
noncomputable def v31795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 26 ⟨7, 48629, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31796. -/
noncomputable def v31796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 27 ⟨7, 48629, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31797. -/
noncomputable def v31797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 28 ⟨7, 48629, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31798. -/
noncomputable def v31798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 29 ⟨7, 48629, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31799. -/
noncomputable def v31799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 30 ⟨7, 48629, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31800. -/
noncomputable def v31800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 31 ⟨7, 48629, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31801. -/
noncomputable def v31801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 32 ⟨7, 48629, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31802. -/
noncomputable def v31802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 33 ⟨7, 48629, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31803. -/
noncomputable def v31803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 34 ⟨7, 48629, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31804. -/
noncomputable def v31804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 35 ⟨7, 48629, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31805. -/
noncomputable def v31805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 36 ⟨7, 48629, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31806. -/
noncomputable def v31806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 37 ⟨7, 48629, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31807. -/
noncomputable def v31807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 38 ⟨7, 48629, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31808. -/
noncomputable def v31808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 39 ⟨7, 48629, 5, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31809. -/
noncomputable def v31809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 40 ⟨7, 48629, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31810. -/
noncomputable def v31810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 41 ⟨7, 48629, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31811. -/
noncomputable def v31811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 42 ⟨7, 48629, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31812. -/
noncomputable def v31812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 43 ⟨7, 48629, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31813. -/
noncomputable def v31813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 44 ⟨7, 48629, 6, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31814. -/
noncomputable def v31814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 45 ⟨7, 48629, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31815. -/
noncomputable def v31815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 46 ⟨7, 48629, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31816. -/
noncomputable def v31816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 47 ⟨7, 48629, 6, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31817. -/
noncomputable def v31817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 48 ⟨7, 48629, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31818. -/
noncomputable def v31818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 49 ⟨7, 48629, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31819. -/
noncomputable def v31819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 50 ⟨7, 48629, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31820. -/
noncomputable def v31820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 51 ⟨7, 48629, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31821. -/
noncomputable def v31821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 52 ⟨7, 48629, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31822. -/
noncomputable def v31822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 53 ⟨7, 48629, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31823. -/
noncomputable def v31823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 54 ⟨7, 48629, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31824. -/
noncomputable def v31824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 55 ⟨7, 48629, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31825. -/
noncomputable def v31825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 56 ⟨7, 48629, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31826. -/
noncomputable def v31826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 57 ⟨7, 48629, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31827. -/
noncomputable def v31827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 58 ⟨7, 48629, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31828. -/
noncomputable def v31828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 59 ⟨7, 48629, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31829. -/
noncomputable def v31829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 60 ⟨7, 48629, 8, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31830. -/
noncomputable def v31830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 61 ⟨7, 48629, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31831. -/
noncomputable def v31831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 62 ⟨7, 48629, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31832. -/
noncomputable def v31832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 63 ⟨7, 48629, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31833. -/
noncomputable def v31833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 64 ⟨7, 48629, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31834. -/
noncomputable def v31834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 65 ⟨7, 48629, 10, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31835. -/
noncomputable def v31835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 66 ⟨7, 48629, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31836. -/
noncomputable def v31836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 67 ⟨7, 48629, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31837. -/
noncomputable def v31837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 68 ⟨7, 48629, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31838. -/
noncomputable def v31838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 69 ⟨7, 48629, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31839. -/
noncomputable def v31839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 70 ⟨7, 48629, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31840. -/
noncomputable def v31840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 71 ⟨7, 48629, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31841. -/
noncomputable def v31841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 72 ⟨7, 48629, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31842. -/
noncomputable def v31842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 73 ⟨7, 48629, 12, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31843. -/
noncomputable def v31843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 74 ⟨7, 48629, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31844. -/
noncomputable def v31844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 75 ⟨7, 48629, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31845. -/
noncomputable def v31845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 76 ⟨7, 48629, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 31846. -/
noncomputable def v31846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48629 group7_48629_valid 77 ⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
end EN.Certificate.SharedKeys
