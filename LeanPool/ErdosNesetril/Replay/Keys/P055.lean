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
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048756

/-! Certify the serialized canonical keys of the patterns used in the replay. -/


@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The verified pattern and serialization equality for canonical key entry 33161. -/
noncomputable def v33161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 0 ⟨7, 48822, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33162. -/
noncomputable def v33162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 1 ⟨7, 48822, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33163. -/
noncomputable def v33163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 2 ⟨7, 48822, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33164. -/
noncomputable def v33164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 3 ⟨7, 48822, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33165. -/
noncomputable def v33165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 4 ⟨7, 48822, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33166. -/
noncomputable def v33166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 5 ⟨7, 48822, 1, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33167. -/
noncomputable def v33167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 6 ⟨7, 48822, 1, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33168. -/
noncomputable def v33168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 7 ⟨7, 48822, 1, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33169. -/
noncomputable def v33169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 8 ⟨7, 48822, 1, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33170. -/
noncomputable def v33170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 9 ⟨7, 48822, 1, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33171. -/
noncomputable def v33171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 10 ⟨7, 48822, 1, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33172. -/
noncomputable def v33172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 11 ⟨7, 48822, 2, 2, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33173. -/
noncomputable def v33173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 12 ⟨7, 48822, 2, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33174. -/
noncomputable def v33174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 13 ⟨7, 48822, 2, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33175. -/
noncomputable def v33175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 14 ⟨7, 48822, 2, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33176. -/
noncomputable def v33176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 15 ⟨7, 48822, 2, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33177. -/
noncomputable def v33177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 16 ⟨7, 48822, 2, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33178. -/
noncomputable def v33178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 17 ⟨7, 48822, 2, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33179. -/
noncomputable def v33179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 18 ⟨7, 48822, 2, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33180. -/
noncomputable def v33180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 19 ⟨7, 48822, 2, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33181. -/
noncomputable def v33181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 20 ⟨7, 48822, 2, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33182. -/
noncomputable def v33182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 21 ⟨7, 48822, 4, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33183. -/
noncomputable def v33183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 22 ⟨7, 48822, 4, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33184. -/
noncomputable def v33184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 23 ⟨7, 48822, 4, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33185. -/
noncomputable def v33185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 24 ⟨7, 48822, 4, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33186. -/
noncomputable def v33186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 25 ⟨7, 48822, 4, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33187. -/
noncomputable def v33187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 26 ⟨7, 48822, 4, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33188. -/
noncomputable def v33188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 27 ⟨7, 48822, 4, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33189. -/
noncomputable def v33189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 28 ⟨7, 48822, 4, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33190. -/
noncomputable def v33190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 29 ⟨7, 48822, 4, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33191. -/
noncomputable def v33191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 30 ⟨7, 48822, 5, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33192. -/
noncomputable def v33192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 31 ⟨7, 48822, 5, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33193. -/
noncomputable def v33193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 32 ⟨7, 48822, 5, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33194. -/
noncomputable def v33194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 33 ⟨7, 48822, 5, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33195. -/
noncomputable def v33195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 34 ⟨7, 48822, 5, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33196. -/
noncomputable def v33196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 35 ⟨7, 48822, 5, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33197. -/
noncomputable def v33197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 36 ⟨7, 48822, 5, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33198. -/
noncomputable def v33198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 37 ⟨7, 48822, 5, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33199. -/
noncomputable def v33199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 38 ⟨7, 48822, 7, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33200. -/
noncomputable def v33200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 39 ⟨7, 48822, 7, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33201. -/
noncomputable def v33201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 40 ⟨7, 48822, 7, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33202. -/
noncomputable def v33202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 41 ⟨7, 48822, 7, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33203. -/
noncomputable def v33203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 42 ⟨7, 48822, 7, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33204. -/
noncomputable def v33204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 43 ⟨7, 48822, 7, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33205. -/
noncomputable def v33205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 44 ⟨7, 48822, 7, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33206. -/
noncomputable def v33206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 45 ⟨7, 48822, 9, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33207. -/
noncomputable def v33207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 46 ⟨7, 48822, 9, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33208. -/
noncomputable def v33208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 47 ⟨7, 48822, 9, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33209. -/
noncomputable def v33209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 48 ⟨7, 48822, 9, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33210. -/
noncomputable def v33210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 49 ⟨7, 48822, 9, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33211. -/
noncomputable def v33211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 50 ⟨7, 48822, 9, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33212. -/
noncomputable def v33212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 51 ⟨7, 48822, 10, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33213. -/
noncomputable def v33213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 52 ⟨7, 48822, 10, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33214. -/
noncomputable def v33214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 53 ⟨7, 48822, 10, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33215. -/
noncomputable def v33215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 54 ⟨7, 48822, 10, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33216. -/
noncomputable def v33216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 55 ⟨7, 48822, 10, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33217. -/
noncomputable def v33217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 56 ⟨7, 48822, 11, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33218. -/
noncomputable def v33218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 57 ⟨7, 48822, 11, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33219. -/
noncomputable def v33219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 58 ⟨7, 48822, 11, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33220. -/
noncomputable def v33220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 59 ⟨7, 48822, 11, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33221. -/
noncomputable def v33221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 60 ⟨7, 48822, 12, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33222. -/
noncomputable def v33222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 61 ⟨7, 48822, 12, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33223. -/
noncomputable def v33223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 62 ⟨7, 48822, 12, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33224. -/
noncomputable def v33224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 63 ⟨7, 48822, 13, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33225. -/
noncomputable def v33225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 64 ⟨7, 48822, 13, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33226. -/
noncomputable def v33226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822
    EN.Certificate.ReplayTargetKeys.Mask0048822.keys48822_valid 65 ⟨7, 48822, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48823. -/
noncomputable def group7Mask48823 : List PatternKey := [⟨7, 48823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48823, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48823, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823,
    0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 0, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 0, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 0, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48823, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48823, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48823, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823,
    1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 1, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 1, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48823, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 2, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48823, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48823, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823,
    2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 4, 4,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 4, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48823, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48823, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48823, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48823, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48823, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823,
    5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 5, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 7, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48823, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48823, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48823, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48823, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823,
    9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 10,
    10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 10, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 10, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 11, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48823, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 11, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48823, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48823, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48823, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 15, 15, #[0, 0, 0, 0, 0, 0, 0
    ]⟩]
theorem group7_48823_valid : ∀ k ∈ group7Mask48823, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48823 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 33227. -/
noncomputable def v33227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 0 ⟨7, 48823, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33228. -/
noncomputable def v33228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 1 ⟨7, 48823, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33229. -/
noncomputable def v33229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 2 ⟨7, 48823, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33230. -/
noncomputable def v33230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 3 ⟨7, 48823, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33231. -/
noncomputable def v33231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 4 ⟨7, 48823, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33232. -/
noncomputable def v33232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 5 ⟨7, 48823, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33233. -/
noncomputable def v33233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 6 ⟨7, 48823, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33234. -/
noncomputable def v33234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 7 ⟨7, 48823, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33235. -/
noncomputable def v33235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 8 ⟨7, 48823, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33236. -/
noncomputable def v33236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 9 ⟨7, 48823, 0, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33237. -/
noncomputable def v33237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 10 ⟨7, 48823, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33238. -/
noncomputable def v33238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 11 ⟨7, 48823, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33239. -/
noncomputable def v33239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 12 ⟨7, 48823, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33240. -/
noncomputable def v33240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 13 ⟨7, 48823, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33241. -/
noncomputable def v33241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 14 ⟨7, 48823, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33242. -/
noncomputable def v33242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 15 ⟨7, 48823, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33243. -/
noncomputable def v33243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 16 ⟨7, 48823, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33244. -/
noncomputable def v33244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 17 ⟨7, 48823, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33245. -/
noncomputable def v33245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 18 ⟨7, 48823, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33246. -/
noncomputable def v33246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 19 ⟨7, 48823, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33247. -/
noncomputable def v33247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 20 ⟨7, 48823, 1, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33248. -/
noncomputable def v33248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 21 ⟨7, 48823, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33249. -/
noncomputable def v33249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 22 ⟨7, 48823, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33250. -/
noncomputable def v33250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 23 ⟨7, 48823, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33251. -/
noncomputable def v33251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 24 ⟨7, 48823, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33252. -/
noncomputable def v33252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 25 ⟨7, 48823, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33253. -/
noncomputable def v33253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 26 ⟨7, 48823, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33254. -/
noncomputable def v33254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 27 ⟨7, 48823, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33255. -/
noncomputable def v33255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 28 ⟨7, 48823, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33256. -/
noncomputable def v33256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 29 ⟨7, 48823, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33257. -/
noncomputable def v33257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 30 ⟨7, 48823, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33258. -/
noncomputable def v33258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 31 ⟨7, 48823, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33259. -/
noncomputable def v33259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 32 ⟨7, 48823, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33260. -/
noncomputable def v33260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 33 ⟨7, 48823, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33261. -/
noncomputable def v33261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 34 ⟨7, 48823, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33262. -/
noncomputable def v33262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 35 ⟨7, 48823, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33263. -/
noncomputable def v33263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 36 ⟨7, 48823, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33264. -/
noncomputable def v33264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 37 ⟨7, 48823, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33265. -/
noncomputable def v33265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 38 ⟨7, 48823, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33266. -/
noncomputable def v33266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 39 ⟨7, 48823, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33267. -/
noncomputable def v33267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 40 ⟨7, 48823, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33268. -/
noncomputable def v33268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 41 ⟨7, 48823, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33269. -/
noncomputable def v33269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 42 ⟨7, 48823, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33270. -/
noncomputable def v33270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 43 ⟨7, 48823, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33271. -/
noncomputable def v33271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 44 ⟨7, 48823, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33272. -/
noncomputable def v33272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 45 ⟨7, 48823, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33273. -/
noncomputable def v33273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 46 ⟨7, 48823, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33274. -/
noncomputable def v33274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 47 ⟨7, 48823, 5, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33275. -/
noncomputable def v33275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 48 ⟨7, 48823, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33276. -/
noncomputable def v33276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 49 ⟨7, 48823, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33277. -/
noncomputable def v33277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 50 ⟨7, 48823, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33278. -/
noncomputable def v33278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 51 ⟨7, 48823, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33279. -/
noncomputable def v33279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 52 ⟨7, 48823, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33280. -/
noncomputable def v33280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 53 ⟨7, 48823, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33281. -/
noncomputable def v33281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 54 ⟨7, 48823, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33282. -/
noncomputable def v33282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 55 ⟨7, 48823, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33283. -/
noncomputable def v33283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 56 ⟨7, 48823, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33284. -/
noncomputable def v33284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 57 ⟨7, 48823, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33285. -/
noncomputable def v33285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 58 ⟨7, 48823, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33286. -/
noncomputable def v33286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 59 ⟨7, 48823, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33287. -/
noncomputable def v33287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 60 ⟨7, 48823, 9, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33288. -/
noncomputable def v33288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 61 ⟨7, 48823, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33289. -/
noncomputable def v33289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 62 ⟨7, 48823, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33290. -/
noncomputable def v33290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 63 ⟨7, 48823, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33291. -/
noncomputable def v33291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 64 ⟨7, 48823, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33292. -/
noncomputable def v33292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 65 ⟨7, 48823, 10, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33293. -/
noncomputable def v33293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 66 ⟨7, 48823, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33294. -/
noncomputable def v33294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 67 ⟨7, 48823, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33295. -/
noncomputable def v33295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 68 ⟨7, 48823, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33296. -/
noncomputable def v33296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 69 ⟨7, 48823, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33297. -/
noncomputable def v33297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 70 ⟨7, 48823, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33298. -/
noncomputable def v33298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 71 ⟨7, 48823, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33299. -/
noncomputable def v33299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 72 ⟨7, 48823, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33300. -/
noncomputable def v33300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 73 ⟨7, 48823, 12, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33301. -/
noncomputable def v33301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 74 ⟨7, 48823, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33302. -/
noncomputable def v33302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 75 ⟨7, 48823, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33303. -/
noncomputable def v33303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 76 ⟨7, 48823, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33304. -/
noncomputable def v33304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48823 group7_48823_valid 77 ⟨7, 48823, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33305. -/
noncomputable def v33305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824
    EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824_valid 0 ⟨7, 48824, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33306. -/
noncomputable def v33306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824
    EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824_valid 1 ⟨7, 48824, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33307. -/
noncomputable def v33307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824
    EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824_valid 2 ⟨7, 48824, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33308. -/
noncomputable def v33308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824
    EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824_valid 3 ⟨7, 48824, 3, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33309. -/
noncomputable def v33309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824
    EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824_valid 4 ⟨7, 48824, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33310. -/
noncomputable def v33310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824
    EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824_valid 5 ⟨7, 48824, 3, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33311. -/
noncomputable def v33311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824
    EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824_valid 6 ⟨7, 48824, 3, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33312. -/
noncomputable def v33312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824
    EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824_valid 7 ⟨7, 48824, 3, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33313. -/
noncomputable def v33313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824
    EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824_valid 8 ⟨7, 48824, 3, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33314. -/
noncomputable def v33314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824
    EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824_valid 9 ⟨7, 48824, 3, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33315. -/
noncomputable def v33315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824
    EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824_valid 10 ⟨7, 48824, 4, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33316. -/
noncomputable def v33316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824
    EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824_valid 11 ⟨7, 48824, 4, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33317. -/
noncomputable def v33317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824
    EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824_valid 12 ⟨7, 48824, 4, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33318. -/
noncomputable def v33318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824
    EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824_valid 13 ⟨7, 48824, 4, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33319. -/
noncomputable def v33319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824
    EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824_valid 14 ⟨7, 48824, 4, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33320. -/
noncomputable def v33320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824
    EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824_valid 15 ⟨7, 48824, 4, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33321. -/
noncomputable def v33321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824
    EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824_valid 16 ⟨7, 48824, 4, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33322. -/
noncomputable def v33322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824
    EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824_valid 17 ⟨7, 48824, 4, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33323. -/
noncomputable def v33323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824
    EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824_valid 18 ⟨7, 48824, 5, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33324. -/
noncomputable def v33324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824
    EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824_valid 19 ⟨7, 48824, 5, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33325. -/
noncomputable def v33325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824
    EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824_valid 20 ⟨7, 48824, 5, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33326. -/
noncomputable def v33326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824
    EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824_valid 21 ⟨7, 48824, 5, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33327. -/
noncomputable def v33327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824
    EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824_valid 22 ⟨7, 48824, 5, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33328. -/
noncomputable def v33328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824
    EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824_valid 23 ⟨7, 48824, 5, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33329. -/
noncomputable def v33329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824
    EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824_valid 24 ⟨7, 48824, 11, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33330. -/
noncomputable def v33330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824
    EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824_valid 25 ⟨7, 48824, 11, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33331. -/
noncomputable def v33331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824
    EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824_valid 26 ⟨7, 48824, 11, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33332. -/
noncomputable def v33332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824
    EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824_valid 27 ⟨7, 48824, 11, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33333. -/
noncomputable def v33333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824
    EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824_valid 28 ⟨7, 48824, 13, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33334. -/
noncomputable def v33334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824
    EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824_valid 29 ⟨7, 48824, 13, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33335. -/
noncomputable def v33335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824
    EN.Certificate.ReplayTargetKeys.Mask0048824.keys48824_valid 30 ⟨7, 48824, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48825. -/
noncomputable def group7Mask48825 : List PatternKey := [⟨7, 48825, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48825, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48825, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825,
    0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 3, 3,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 3, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48825, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48825, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 3, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48825, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48825, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825,
    4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 4, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 4, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 4, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48825, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48825, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 5, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48825, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48825, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48825, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48825, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48825, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_48825_valid : ∀ k ∈ group7Mask48825, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48825 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 33336. -/
noncomputable def v33336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 0 ⟨7, 48825, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33337. -/
noncomputable def v33337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 1 ⟨7, 48825, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33338. -/
noncomputable def v33338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 2 ⟨7, 48825, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33339. -/
noncomputable def v33339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 3 ⟨7, 48825, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33340. -/
noncomputable def v33340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 4 ⟨7, 48825, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33341. -/
noncomputable def v33341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 5 ⟨7, 48825, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33342. -/
noncomputable def v33342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 6 ⟨7, 48825, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33343. -/
noncomputable def v33343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 7 ⟨7, 48825, 3, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33344. -/
noncomputable def v33344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 8 ⟨7, 48825, 3, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33345. -/
noncomputable def v33345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 9 ⟨7, 48825, 3, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33346. -/
noncomputable def v33346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 10 ⟨7, 48825, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33347. -/
noncomputable def v33347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 11 ⟨7, 48825, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33348. -/
noncomputable def v33348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 12 ⟨7, 48825, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33349. -/
noncomputable def v33349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 13 ⟨7, 48825, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33350. -/
noncomputable def v33350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 14 ⟨7, 48825, 3, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33351. -/
noncomputable def v33351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 15 ⟨7, 48825, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33352. -/
noncomputable def v33352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 16 ⟨7, 48825, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33353. -/
noncomputable def v33353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 17 ⟨7, 48825, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33354. -/
noncomputable def v33354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 18 ⟨7, 48825, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33355. -/
noncomputable def v33355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 19 ⟨7, 48825, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33356. -/
noncomputable def v33356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 20 ⟨7, 48825, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33357. -/
noncomputable def v33357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 21 ⟨7, 48825, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33358. -/
noncomputable def v33358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 22 ⟨7, 48825, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33359. -/
noncomputable def v33359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 23 ⟨7, 48825, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33360. -/
noncomputable def v33360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 24 ⟨7, 48825, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33361. -/
noncomputable def v33361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 25 ⟨7, 48825, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33362. -/
noncomputable def v33362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 26 ⟨7, 48825, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33363. -/
noncomputable def v33363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 27 ⟨7, 48825, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33364. -/
noncomputable def v33364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 28 ⟨7, 48825, 5, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33365. -/
noncomputable def v33365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 29 ⟨7, 48825, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33366. -/
noncomputable def v33366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 30 ⟨7, 48825, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33367. -/
noncomputable def v33367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 31 ⟨7, 48825, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33368. -/
noncomputable def v33368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 32 ⟨7, 48825, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33369. -/
noncomputable def v33369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 33 ⟨7, 48825, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33370. -/
noncomputable def v33370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 34 ⟨7, 48825, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33371. -/
noncomputable def v33371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 35 ⟨7, 48825, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33372. -/
noncomputable def v33372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 36 ⟨7, 48825, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33373. -/
noncomputable def v33373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48825 group7_48825_valid 37 ⟨7, 48825, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48826. -/
noncomputable def group7Mask48826 : List PatternKey := [⟨7, 48826, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48826, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48826, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826,
    1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 1, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 1, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 3, 3, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48826, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 3, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48826, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48826, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826,
    3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 3, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 4, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48826, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48826, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 4, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48826, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48826, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826,
    5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 5, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 5, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 5, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48826, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 7, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48826, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48826, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48826, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826,
    9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 9, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 9, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 10, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48826, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 10, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48826, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48826, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48826, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 12, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 48826, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 48826, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48826, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_48826_valid : ∀ k ∈ group7Mask48826, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48826 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 33374. -/
noncomputable def v33374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 0 ⟨7, 48826, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33375. -/
noncomputable def v33375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 1 ⟨7, 48826, 1, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33376. -/
noncomputable def v33376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 2 ⟨7, 48826, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33377. -/
noncomputable def v33377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 3 ⟨7, 48826, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33378. -/
noncomputable def v33378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 4 ⟨7, 48826, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33379. -/
noncomputable def v33379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 5 ⟨7, 48826, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33380. -/
noncomputable def v33380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 6 ⟨7, 48826, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33381. -/
noncomputable def v33381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 7 ⟨7, 48826, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33382. -/
noncomputable def v33382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 8 ⟨7, 48826, 1, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33383. -/
noncomputable def v33383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 9 ⟨7, 48826, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33384. -/
noncomputable def v33384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 10 ⟨7, 48826, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33385. -/
noncomputable def v33385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 11 ⟨7, 48826, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33386. -/
noncomputable def v33386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 12 ⟨7, 48826, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33387. -/
noncomputable def v33387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 13 ⟨7, 48826, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33388. -/
noncomputable def v33388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 14 ⟨7, 48826, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33389. -/
noncomputable def v33389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 15 ⟨7, 48826, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33390. -/
noncomputable def v33390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 16 ⟨7, 48826, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33391. -/
noncomputable def v33391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 17 ⟨7, 48826, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33392. -/
noncomputable def v33392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 18 ⟨7, 48826, 3, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33393. -/
noncomputable def v33393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 19 ⟨7, 48826, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33394. -/
noncomputable def v33394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 20 ⟨7, 48826, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33395. -/
noncomputable def v33395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 21 ⟨7, 48826, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33396. -/
noncomputable def v33396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 22 ⟨7, 48826, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33397. -/
noncomputable def v33397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 23 ⟨7, 48826, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33398. -/
noncomputable def v33398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 24 ⟨7, 48826, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33399. -/
noncomputable def v33399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 25 ⟨7, 48826, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33400. -/
noncomputable def v33400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 26 ⟨7, 48826, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33401. -/
noncomputable def v33401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 27 ⟨7, 48826, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33402. -/
noncomputable def v33402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 28 ⟨7, 48826, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33403. -/
noncomputable def v33403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 29 ⟨7, 48826, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33404. -/
noncomputable def v33404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 30 ⟨7, 48826, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33405. -/
noncomputable def v33405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 31 ⟨7, 48826, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33406. -/
noncomputable def v33406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 32 ⟨7, 48826, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33407. -/
noncomputable def v33407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 33 ⟨7, 48826, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33408. -/
noncomputable def v33408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 34 ⟨7, 48826, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33409. -/
noncomputable def v33409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 35 ⟨7, 48826, 5, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33410. -/
noncomputable def v33410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 36 ⟨7, 48826, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33411. -/
noncomputable def v33411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 37 ⟨7, 48826, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33412. -/
noncomputable def v33412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 38 ⟨7, 48826, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33413. -/
noncomputable def v33413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 39 ⟨7, 48826, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33414. -/
noncomputable def v33414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 40 ⟨7, 48826, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33415. -/
noncomputable def v33415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 41 ⟨7, 48826, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33416. -/
noncomputable def v33416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 42 ⟨7, 48826, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33417. -/
noncomputable def v33417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 43 ⟨7, 48826, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33418. -/
noncomputable def v33418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 44 ⟨7, 48826, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33419. -/
noncomputable def v33419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 45 ⟨7, 48826, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33420. -/
noncomputable def v33420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 46 ⟨7, 48826, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33421. -/
noncomputable def v33421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 47 ⟨7, 48826, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33422. -/
noncomputable def v33422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 48 ⟨7, 48826, 9, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33423. -/
noncomputable def v33423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 49 ⟨7, 48826, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33424. -/
noncomputable def v33424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 50 ⟨7, 48826, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33425. -/
noncomputable def v33425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 51 ⟨7, 48826, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33426. -/
noncomputable def v33426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 52 ⟨7, 48826, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33427. -/
noncomputable def v33427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 53 ⟨7, 48826, 10, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33428. -/
noncomputable def v33428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 54 ⟨7, 48826, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33429. -/
noncomputable def v33429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 55 ⟨7, 48826, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33430. -/
noncomputable def v33430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 56 ⟨7, 48826, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33431. -/
noncomputable def v33431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 57 ⟨7, 48826, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33432. -/
noncomputable def v33432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 58 ⟨7, 48826, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33433. -/
noncomputable def v33433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 59 ⟨7, 48826, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33434. -/
noncomputable def v33434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 60 ⟨7, 48826, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33435. -/
noncomputable def v33435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 61 ⟨7, 48826, 12, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33436. -/
noncomputable def v33436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 62 ⟨7, 48826, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33437. -/
noncomputable def v33437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 63 ⟨7, 48826, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33438. -/
noncomputable def v33438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 64 ⟨7, 48826, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33439. -/
noncomputable def v33439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48826 group7_48826_valid 65 ⟨7, 48826, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48827. -/
noncomputable def group7Mask48827 : List PatternKey := [⟨7, 48827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48827, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48827, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827,
    0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 0, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 0, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 0, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48827, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 1, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48827, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48827, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827,
    1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 1, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 1, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48827, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 3, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48827, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48827, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827,
    3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 4, 4,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 4, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48827, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48827, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48827, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48827, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48827, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827,
    5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 5, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 7, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48827, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48827, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48827, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48827, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48827, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827,
    9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 10,
    10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 10, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 10, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 11, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48827, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 11, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48827, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48827, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48827, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 15, 15, #[0, 0, 0, 0, 0, 0, 0
    ]⟩]
theorem group7_48827_valid : ∀ k ∈ group7Mask48827, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48827 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 33440. -/
noncomputable def v33440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 0 ⟨7, 48827, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33441. -/
noncomputable def v33441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 1 ⟨7, 48827, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33442. -/
noncomputable def v33442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 2 ⟨7, 48827, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33443. -/
noncomputable def v33443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 3 ⟨7, 48827, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33444. -/
noncomputable def v33444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 4 ⟨7, 48827, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33445. -/
noncomputable def v33445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 5 ⟨7, 48827, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33446. -/
noncomputable def v33446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 6 ⟨7, 48827, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33447. -/
noncomputable def v33447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 7 ⟨7, 48827, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33448. -/
noncomputable def v33448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 8 ⟨7, 48827, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33449. -/
noncomputable def v33449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 9 ⟨7, 48827, 0, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33450. -/
noncomputable def v33450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 10 ⟨7, 48827, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33451. -/
noncomputable def v33451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 11 ⟨7, 48827, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33452. -/
noncomputable def v33452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 12 ⟨7, 48827, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33453. -/
noncomputable def v33453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 13 ⟨7, 48827, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33454. -/
noncomputable def v33454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 14 ⟨7, 48827, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33455. -/
noncomputable def v33455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 15 ⟨7, 48827, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33456. -/
noncomputable def v33456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 16 ⟨7, 48827, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33457. -/
noncomputable def v33457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 17 ⟨7, 48827, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33458. -/
noncomputable def v33458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 18 ⟨7, 48827, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33459. -/
noncomputable def v33459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 19 ⟨7, 48827, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33460. -/
noncomputable def v33460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 20 ⟨7, 48827, 1, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33461. -/
noncomputable def v33461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 21 ⟨7, 48827, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33462. -/
noncomputable def v33462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 22 ⟨7, 48827, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33463. -/
noncomputable def v33463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 23 ⟨7, 48827, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33464. -/
noncomputable def v33464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 24 ⟨7, 48827, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33465. -/
noncomputable def v33465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 25 ⟨7, 48827, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33466. -/
noncomputable def v33466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 26 ⟨7, 48827, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33467. -/
noncomputable def v33467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 27 ⟨7, 48827, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33468. -/
noncomputable def v33468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 28 ⟨7, 48827, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33469. -/
noncomputable def v33469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 29 ⟨7, 48827, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33470. -/
noncomputable def v33470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 30 ⟨7, 48827, 3, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33471. -/
noncomputable def v33471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 31 ⟨7, 48827, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33472. -/
noncomputable def v33472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 32 ⟨7, 48827, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33473. -/
noncomputable def v33473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 33 ⟨7, 48827, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33474. -/
noncomputable def v33474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 34 ⟨7, 48827, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33475. -/
noncomputable def v33475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 35 ⟨7, 48827, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33476. -/
noncomputable def v33476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 36 ⟨7, 48827, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33477. -/
noncomputable def v33477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 37 ⟨7, 48827, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33478. -/
noncomputable def v33478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 38 ⟨7, 48827, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33479. -/
noncomputable def v33479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 39 ⟨7, 48827, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33480. -/
noncomputable def v33480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 40 ⟨7, 48827, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33481. -/
noncomputable def v33481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 41 ⟨7, 48827, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33482. -/
noncomputable def v33482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 42 ⟨7, 48827, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33483. -/
noncomputable def v33483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 43 ⟨7, 48827, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33484. -/
noncomputable def v33484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 44 ⟨7, 48827, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33485. -/
noncomputable def v33485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 45 ⟨7, 48827, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33486. -/
noncomputable def v33486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 46 ⟨7, 48827, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33487. -/
noncomputable def v33487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 47 ⟨7, 48827, 5, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33488. -/
noncomputable def v33488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 48 ⟨7, 48827, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33489. -/
noncomputable def v33489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 49 ⟨7, 48827, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33490. -/
noncomputable def v33490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 50 ⟨7, 48827, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33491. -/
noncomputable def v33491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 51 ⟨7, 48827, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33492. -/
noncomputable def v33492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 52 ⟨7, 48827, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33493. -/
noncomputable def v33493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 53 ⟨7, 48827, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33494. -/
noncomputable def v33494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 54 ⟨7, 48827, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33495. -/
noncomputable def v33495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 55 ⟨7, 48827, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33496. -/
noncomputable def v33496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 56 ⟨7, 48827, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33497. -/
noncomputable def v33497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 57 ⟨7, 48827, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33498. -/
noncomputable def v33498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 58 ⟨7, 48827, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33499. -/
noncomputable def v33499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 59 ⟨7, 48827, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33500. -/
noncomputable def v33500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 60 ⟨7, 48827, 9, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33501. -/
noncomputable def v33501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 61 ⟨7, 48827, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33502. -/
noncomputable def v33502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 62 ⟨7, 48827, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33503. -/
noncomputable def v33503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 63 ⟨7, 48827, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33504. -/
noncomputable def v33504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 64 ⟨7, 48827, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33505. -/
noncomputable def v33505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 65 ⟨7, 48827, 10, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33506. -/
noncomputable def v33506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 66 ⟨7, 48827, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33507. -/
noncomputable def v33507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 67 ⟨7, 48827, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33508. -/
noncomputable def v33508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 68 ⟨7, 48827, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33509. -/
noncomputable def v33509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 69 ⟨7, 48827, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33510. -/
noncomputable def v33510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 70 ⟨7, 48827, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33511. -/
noncomputable def v33511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 71 ⟨7, 48827, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33512. -/
noncomputable def v33512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 72 ⟨7, 48827, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33513. -/
noncomputable def v33513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 73 ⟨7, 48827, 12, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33514. -/
noncomputable def v33514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 74 ⟨7, 48827, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33515. -/
noncomputable def v33515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 75 ⟨7, 48827, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33516. -/
noncomputable def v33516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 76 ⟨7, 48827, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33517. -/
noncomputable def v33517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48827 group7_48827_valid 77 ⟨7, 48827, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48828. -/
noncomputable def group7Mask48828 : List PatternKey := [⟨7, 48828, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48828, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48828, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828,
    2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 2, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 2, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 3, 3, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48828, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 3, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48828, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48828, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828,
    3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 3, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 4, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48828, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48828, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 4, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48828, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48828, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828,
    5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 5, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 5, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 5, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48828, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 7, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48828, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48828, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48828, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828,
    9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 9, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 9, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 10, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48828, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 10, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48828, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48828, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48828, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 12, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 48828, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 48828, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48828, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_48828_valid : ∀ k ∈ group7Mask48828, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48828 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 33518. -/
noncomputable def v33518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 0 ⟨7, 48828, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33519. -/
noncomputable def v33519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 1 ⟨7, 48828, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33520. -/
noncomputable def v33520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 2 ⟨7, 48828, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33521. -/
noncomputable def v33521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 3 ⟨7, 48828, 2, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33522. -/
noncomputable def v33522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 4 ⟨7, 48828, 2, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33523. -/
noncomputable def v33523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 5 ⟨7, 48828, 2, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33524. -/
noncomputable def v33524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 6 ⟨7, 48828, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33525. -/
noncomputable def v33525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 7 ⟨7, 48828, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33526. -/
noncomputable def v33526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 8 ⟨7, 48828, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33527. -/
noncomputable def v33527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 9 ⟨7, 48828, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33528. -/
noncomputable def v33528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 10 ⟨7, 48828, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33529. -/
noncomputable def v33529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 11 ⟨7, 48828, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33530. -/
noncomputable def v33530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 12 ⟨7, 48828, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33531. -/
noncomputable def v33531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 13 ⟨7, 48828, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33532. -/
noncomputable def v33532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 14 ⟨7, 48828, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33533. -/
noncomputable def v33533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 15 ⟨7, 48828, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33534. -/
noncomputable def v33534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 16 ⟨7, 48828, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33535. -/
noncomputable def v33535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 17 ⟨7, 48828, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33536. -/
noncomputable def v33536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 18 ⟨7, 48828, 3, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33537. -/
noncomputable def v33537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 19 ⟨7, 48828, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33538. -/
noncomputable def v33538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 20 ⟨7, 48828, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33539. -/
noncomputable def v33539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 21 ⟨7, 48828, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33540. -/
noncomputable def v33540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 22 ⟨7, 48828, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33541. -/
noncomputable def v33541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 23 ⟨7, 48828, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33542. -/
noncomputable def v33542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 24 ⟨7, 48828, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33543. -/
noncomputable def v33543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 25 ⟨7, 48828, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33544. -/
noncomputable def v33544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 26 ⟨7, 48828, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33545. -/
noncomputable def v33545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 27 ⟨7, 48828, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33546. -/
noncomputable def v33546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 28 ⟨7, 48828, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33547. -/
noncomputable def v33547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 29 ⟨7, 48828, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33548. -/
noncomputable def v33548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 30 ⟨7, 48828, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33549. -/
noncomputable def v33549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 31 ⟨7, 48828, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33550. -/
noncomputable def v33550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 32 ⟨7, 48828, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33551. -/
noncomputable def v33551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 33 ⟨7, 48828, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33552. -/
noncomputable def v33552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 34 ⟨7, 48828, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33553. -/
noncomputable def v33553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 35 ⟨7, 48828, 5, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33554. -/
noncomputable def v33554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 36 ⟨7, 48828, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33555. -/
noncomputable def v33555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 37 ⟨7, 48828, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33556. -/
noncomputable def v33556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 38 ⟨7, 48828, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33557. -/
noncomputable def v33557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 39 ⟨7, 48828, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33558. -/
noncomputable def v33558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 40 ⟨7, 48828, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33559. -/
noncomputable def v33559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 41 ⟨7, 48828, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33560. -/
noncomputable def v33560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 42 ⟨7, 48828, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33561. -/
noncomputable def v33561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 43 ⟨7, 48828, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33562. -/
noncomputable def v33562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 44 ⟨7, 48828, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33563. -/
noncomputable def v33563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 45 ⟨7, 48828, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33564. -/
noncomputable def v33564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 46 ⟨7, 48828, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33565. -/
noncomputable def v33565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 47 ⟨7, 48828, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33566. -/
noncomputable def v33566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 48 ⟨7, 48828, 9, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33567. -/
noncomputable def v33567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 49 ⟨7, 48828, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33568. -/
noncomputable def v33568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 50 ⟨7, 48828, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33569. -/
noncomputable def v33569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 51 ⟨7, 48828, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33570. -/
noncomputable def v33570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 52 ⟨7, 48828, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33571. -/
noncomputable def v33571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 53 ⟨7, 48828, 10, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33572. -/
noncomputable def v33572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 54 ⟨7, 48828, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33573. -/
noncomputable def v33573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 55 ⟨7, 48828, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33574. -/
noncomputable def v33574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 56 ⟨7, 48828, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33575. -/
noncomputable def v33575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 57 ⟨7, 48828, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33576. -/
noncomputable def v33576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 58 ⟨7, 48828, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33577. -/
noncomputable def v33577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 59 ⟨7, 48828, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33578. -/
noncomputable def v33578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 60 ⟨7, 48828, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33579. -/
noncomputable def v33579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 61 ⟨7, 48828, 12, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33580. -/
noncomputable def v33580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 62 ⟨7, 48828, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33581. -/
noncomputable def v33581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 63 ⟨7, 48828, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33582. -/
noncomputable def v33582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 64 ⟨7, 48828, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33583. -/
noncomputable def v33583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48828 group7_48828_valid 65 ⟨7, 48828, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48829. -/
noncomputable def group7Mask48829 : List PatternKey := [⟨7, 48829, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48829, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48829, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829,
    0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 0, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 0, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 0, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48829, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48829, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48829, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829,
    2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 2, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 2, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48829, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 3, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48829, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48829, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829,
    3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 4, 4,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 4, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48829, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48829, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48829, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48829, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48829, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829,
    5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 5, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 7, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48829, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48829, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48829, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48829, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48829, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829,
    9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 10,
    10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 10, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 10, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 11, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48829, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 11, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48829, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48829, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48829, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 15, 15, #[0, 0, 0, 0, 0, 0, 0
    ]⟩]
theorem group7_48829_valid : ∀ k ∈ group7Mask48829, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48829 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 33584. -/
noncomputable def v33584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 0 ⟨7, 48829, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33585. -/
noncomputable def v33585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 1 ⟨7, 48829, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33586. -/
noncomputable def v33586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 2 ⟨7, 48829, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33587. -/
noncomputable def v33587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 3 ⟨7, 48829, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33588. -/
noncomputable def v33588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 4 ⟨7, 48829, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33589. -/
noncomputable def v33589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 5 ⟨7, 48829, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33590. -/
noncomputable def v33590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 6 ⟨7, 48829, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33591. -/
noncomputable def v33591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 7 ⟨7, 48829, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33592. -/
noncomputable def v33592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 8 ⟨7, 48829, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33593. -/
noncomputable def v33593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 9 ⟨7, 48829, 0, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33594. -/
noncomputable def v33594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 10 ⟨7, 48829, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33595. -/
noncomputable def v33595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 11 ⟨7, 48829, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33596. -/
noncomputable def v33596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 12 ⟨7, 48829, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33597. -/
noncomputable def v33597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 13 ⟨7, 48829, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33598. -/
noncomputable def v33598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 14 ⟨7, 48829, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33599. -/
noncomputable def v33599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 15 ⟨7, 48829, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33600. -/
noncomputable def v33600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 16 ⟨7, 48829, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33601. -/
noncomputable def v33601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 17 ⟨7, 48829, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33602. -/
noncomputable def v33602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 18 ⟨7, 48829, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33603. -/
noncomputable def v33603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 19 ⟨7, 48829, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33604. -/
noncomputable def v33604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 20 ⟨7, 48829, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33605. -/
noncomputable def v33605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 21 ⟨7, 48829, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33606. -/
noncomputable def v33606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 22 ⟨7, 48829, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33607. -/
noncomputable def v33607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 23 ⟨7, 48829, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33608. -/
noncomputable def v33608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 24 ⟨7, 48829, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33609. -/
noncomputable def v33609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 25 ⟨7, 48829, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33610. -/
noncomputable def v33610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 26 ⟨7, 48829, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33611. -/
noncomputable def v33611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 27 ⟨7, 48829, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33612. -/
noncomputable def v33612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 28 ⟨7, 48829, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33613. -/
noncomputable def v33613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 29 ⟨7, 48829, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33614. -/
noncomputable def v33614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 30 ⟨7, 48829, 3, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33615. -/
noncomputable def v33615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 31 ⟨7, 48829, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33616. -/
noncomputable def v33616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 32 ⟨7, 48829, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33617. -/
noncomputable def v33617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 33 ⟨7, 48829, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33618. -/
noncomputable def v33618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 34 ⟨7, 48829, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33619. -/
noncomputable def v33619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 35 ⟨7, 48829, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33620. -/
noncomputable def v33620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 36 ⟨7, 48829, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33621. -/
noncomputable def v33621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 37 ⟨7, 48829, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33622. -/
noncomputable def v33622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 38 ⟨7, 48829, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33623. -/
noncomputable def v33623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 39 ⟨7, 48829, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33624. -/
noncomputable def v33624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 40 ⟨7, 48829, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33625. -/
noncomputable def v33625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 41 ⟨7, 48829, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33626. -/
noncomputable def v33626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 42 ⟨7, 48829, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33627. -/
noncomputable def v33627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 43 ⟨7, 48829, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33628. -/
noncomputable def v33628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 44 ⟨7, 48829, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33629. -/
noncomputable def v33629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 45 ⟨7, 48829, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33630. -/
noncomputable def v33630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 46 ⟨7, 48829, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33631. -/
noncomputable def v33631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 47 ⟨7, 48829, 5, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33632. -/
noncomputable def v33632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 48 ⟨7, 48829, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33633. -/
noncomputable def v33633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 49 ⟨7, 48829, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33634. -/
noncomputable def v33634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 50 ⟨7, 48829, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33635. -/
noncomputable def v33635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 51 ⟨7, 48829, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33636. -/
noncomputable def v33636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 52 ⟨7, 48829, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33637. -/
noncomputable def v33637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 53 ⟨7, 48829, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33638. -/
noncomputable def v33638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 54 ⟨7, 48829, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33639. -/
noncomputable def v33639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 55 ⟨7, 48829, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33640. -/
noncomputable def v33640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 56 ⟨7, 48829, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33641. -/
noncomputable def v33641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 57 ⟨7, 48829, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33642. -/
noncomputable def v33642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 58 ⟨7, 48829, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33643. -/
noncomputable def v33643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 59 ⟨7, 48829, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33644. -/
noncomputable def v33644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 60 ⟨7, 48829, 9, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33645. -/
noncomputable def v33645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 61 ⟨7, 48829, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33646. -/
noncomputable def v33646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 62 ⟨7, 48829, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33647. -/
noncomputable def v33647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 63 ⟨7, 48829, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33648. -/
noncomputable def v33648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 64 ⟨7, 48829, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33649. -/
noncomputable def v33649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 65 ⟨7, 48829, 10, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33650. -/
noncomputable def v33650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 66 ⟨7, 48829, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33651. -/
noncomputable def v33651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 67 ⟨7, 48829, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33652. -/
noncomputable def v33652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 68 ⟨7, 48829, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33653. -/
noncomputable def v33653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 69 ⟨7, 48829, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33654. -/
noncomputable def v33654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 70 ⟨7, 48829, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33655. -/
noncomputable def v33655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 71 ⟨7, 48829, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33656. -/
noncomputable def v33656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 72 ⟨7, 48829, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33657. -/
noncomputable def v33657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 73 ⟨7, 48829, 12, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33658. -/
noncomputable def v33658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 74 ⟨7, 48829, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33659. -/
noncomputable def v33659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 75 ⟨7, 48829, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33660. -/
noncomputable def v33660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 76 ⟨7, 48829, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33661. -/
noncomputable def v33661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48829 group7_48829_valid 77 ⟨7, 48829, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48830. -/
noncomputable def group7Mask48830 : List PatternKey := [⟨7, 48830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48830, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830,
    1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 1, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 1, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 1, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48830, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48830, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48830, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830,
    2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 2, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 2, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48830, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 3, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48830, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48830, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830,
    3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 4, 4,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 4, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48830, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48830, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48830, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48830, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48830, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830,
    5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 5, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 7, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48830, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48830, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48830, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48830, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48830, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830,
    9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 10,
    10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 10, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 10, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 11, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48830, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 11, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48830, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48830, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48830, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0
    ]⟩]
theorem group7_48830_valid : ∀ k ∈ group7Mask48830, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48830 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 33662. -/
noncomputable def v33662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 0 ⟨7, 48830, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33663. -/
noncomputable def v33663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 1 ⟨7, 48830, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33664. -/
noncomputable def v33664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 2 ⟨7, 48830, 1, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33665. -/
noncomputable def v33665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 3 ⟨7, 48830, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33666. -/
noncomputable def v33666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 4 ⟨7, 48830, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33667. -/
noncomputable def v33667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 5 ⟨7, 48830, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33668. -/
noncomputable def v33668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 6 ⟨7, 48830, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33669. -/
noncomputable def v33669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 7 ⟨7, 48830, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33670. -/
noncomputable def v33670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 8 ⟨7, 48830, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33671. -/
noncomputable def v33671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 9 ⟨7, 48830, 1, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33672. -/
noncomputable def v33672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 10 ⟨7, 48830, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33673. -/
noncomputable def v33673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 11 ⟨7, 48830, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33674. -/
noncomputable def v33674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 12 ⟨7, 48830, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33675. -/
noncomputable def v33675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 13 ⟨7, 48830, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33676. -/
noncomputable def v33676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 14 ⟨7, 48830, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33677. -/
noncomputable def v33677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 15 ⟨7, 48830, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33678. -/
noncomputable def v33678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 16 ⟨7, 48830, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33679. -/
noncomputable def v33679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 17 ⟨7, 48830, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33680. -/
noncomputable def v33680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 18 ⟨7, 48830, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33681. -/
noncomputable def v33681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 19 ⟨7, 48830, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33682. -/
noncomputable def v33682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 20 ⟨7, 48830, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33683. -/
noncomputable def v33683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 21 ⟨7, 48830, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33684. -/
noncomputable def v33684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 22 ⟨7, 48830, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33685. -/
noncomputable def v33685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 23 ⟨7, 48830, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33686. -/
noncomputable def v33686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 24 ⟨7, 48830, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33687. -/
noncomputable def v33687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 25 ⟨7, 48830, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33688. -/
noncomputable def v33688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 26 ⟨7, 48830, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33689. -/
noncomputable def v33689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 27 ⟨7, 48830, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33690. -/
noncomputable def v33690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 28 ⟨7, 48830, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33691. -/
noncomputable def v33691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 29 ⟨7, 48830, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33692. -/
noncomputable def v33692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 30 ⟨7, 48830, 3, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33693. -/
noncomputable def v33693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 31 ⟨7, 48830, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33694. -/
noncomputable def v33694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 32 ⟨7, 48830, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33695. -/
noncomputable def v33695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 33 ⟨7, 48830, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33696. -/
noncomputable def v33696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 34 ⟨7, 48830, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33697. -/
noncomputable def v33697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 35 ⟨7, 48830, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33698. -/
noncomputable def v33698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 36 ⟨7, 48830, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33699. -/
noncomputable def v33699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 37 ⟨7, 48830, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33700. -/
noncomputable def v33700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 38 ⟨7, 48830, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33701. -/
noncomputable def v33701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 39 ⟨7, 48830, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33702. -/
noncomputable def v33702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 40 ⟨7, 48830, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33703. -/
noncomputable def v33703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 41 ⟨7, 48830, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33704. -/
noncomputable def v33704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 42 ⟨7, 48830, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33705. -/
noncomputable def v33705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 43 ⟨7, 48830, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33706. -/
noncomputable def v33706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 44 ⟨7, 48830, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33707. -/
noncomputable def v33707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 45 ⟨7, 48830, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33708. -/
noncomputable def v33708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 46 ⟨7, 48830, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33709. -/
noncomputable def v33709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 47 ⟨7, 48830, 5, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33710. -/
noncomputable def v33710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 48 ⟨7, 48830, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33711. -/
noncomputable def v33711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 49 ⟨7, 48830, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33712. -/
noncomputable def v33712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 50 ⟨7, 48830, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33713. -/
noncomputable def v33713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 51 ⟨7, 48830, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33714. -/
noncomputable def v33714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 52 ⟨7, 48830, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33715. -/
noncomputable def v33715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 53 ⟨7, 48830, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33716. -/
noncomputable def v33716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 54 ⟨7, 48830, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33717. -/
noncomputable def v33717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 55 ⟨7, 48830, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33718. -/
noncomputable def v33718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 56 ⟨7, 48830, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33719. -/
noncomputable def v33719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 57 ⟨7, 48830, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33720. -/
noncomputable def v33720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 58 ⟨7, 48830, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33721. -/
noncomputable def v33721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 59 ⟨7, 48830, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33722. -/
noncomputable def v33722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 60 ⟨7, 48830, 9, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33723. -/
noncomputable def v33723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 61 ⟨7, 48830, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33724. -/
noncomputable def v33724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 62 ⟨7, 48830, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33725. -/
noncomputable def v33725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 63 ⟨7, 48830, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33726. -/
noncomputable def v33726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 64 ⟨7, 48830, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33727. -/
noncomputable def v33727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 65 ⟨7, 48830, 10, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33728. -/
noncomputable def v33728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 66 ⟨7, 48830, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33729. -/
noncomputable def v33729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 67 ⟨7, 48830, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33730. -/
noncomputable def v33730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 68 ⟨7, 48830, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33731. -/
noncomputable def v33731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 69 ⟨7, 48830, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33732. -/
noncomputable def v33732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 70 ⟨7, 48830, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33733. -/
noncomputable def v33733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 71 ⟨7, 48830, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33734. -/
noncomputable def v33734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 72 ⟨7, 48830, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33735. -/
noncomputable def v33735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 73 ⟨7, 48830, 12, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33736. -/
noncomputable def v33736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 74 ⟨7, 48830, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33737. -/
noncomputable def v33737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 75 ⟨7, 48830, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33738. -/
noncomputable def v33738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 76 ⟨7, 48830, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33739. -/
noncomputable def v33739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48830 group7_48830_valid 77 ⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48831. -/
noncomputable def group7Mask48831 : List PatternKey := [⟨7, 48831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48831, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48831, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831,
    0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 0, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 0, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48831, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48831, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 1, 1, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 48831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48831, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831,
    1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 1, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 1, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 1, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48831, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48831, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48831, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831,
    2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 2, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 2, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48831, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 3, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48831, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48831, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831,
    3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 4, 4,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 4, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48831, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48831, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48831, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48831, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48831, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831,
    5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 5, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 7, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48831, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48831, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48831, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48831, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831,
    9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 10,
    10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 10, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 10, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 11, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48831, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 11, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48831, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48831, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 15, 15, #[0, 0, 0, 0, 0, 0, 0
    ]⟩]
theorem group7_48831_valid : ∀ k ∈ group7Mask48831, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48831 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 33740. -/
noncomputable def v33740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 0 ⟨7, 48831, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33741. -/
noncomputable def v33741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 1 ⟨7, 48831, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33742. -/
noncomputable def v33742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 2 ⟨7, 48831, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33743. -/
noncomputable def v33743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 3 ⟨7, 48831, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33744. -/
noncomputable def v33744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 4 ⟨7, 48831, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33745. -/
noncomputable def v33745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 5 ⟨7, 48831, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33746. -/
noncomputable def v33746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 6 ⟨7, 48831, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33747. -/
noncomputable def v33747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 7 ⟨7, 48831, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33748. -/
noncomputable def v33748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 8 ⟨7, 48831, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33749. -/
noncomputable def v33749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 9 ⟨7, 48831, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33750. -/
noncomputable def v33750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 10 ⟨7, 48831, 0, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33751. -/
noncomputable def v33751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 11 ⟨7, 48831, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33752. -/
noncomputable def v33752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 12 ⟨7, 48831, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33753. -/
noncomputable def v33753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 13 ⟨7, 48831, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33754. -/
noncomputable def v33754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 14 ⟨7, 48831, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33755. -/
noncomputable def v33755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 15 ⟨7, 48831, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33756. -/
noncomputable def v33756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 16 ⟨7, 48831, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33757. -/
noncomputable def v33757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 17 ⟨7, 48831, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33758. -/
noncomputable def v33758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 18 ⟨7, 48831, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33759. -/
noncomputable def v33759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 19 ⟨7, 48831, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33760. -/
noncomputable def v33760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 20 ⟨7, 48831, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33761. -/
noncomputable def v33761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 21 ⟨7, 48831, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33762. -/
noncomputable def v33762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 22 ⟨7, 48831, 1, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33763. -/
noncomputable def v33763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 23 ⟨7, 48831, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33764. -/
noncomputable def v33764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 24 ⟨7, 48831, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33765. -/
noncomputable def v33765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 25 ⟨7, 48831, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33766. -/
noncomputable def v33766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 26 ⟨7, 48831, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33767. -/
noncomputable def v33767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 27 ⟨7, 48831, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33768. -/
noncomputable def v33768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 28 ⟨7, 48831, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33769. -/
noncomputable def v33769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 29 ⟨7, 48831, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33770. -/
noncomputable def v33770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 30 ⟨7, 48831, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33771. -/
noncomputable def v33771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 31 ⟨7, 48831, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33772. -/
noncomputable def v33772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 32 ⟨7, 48831, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33773. -/
noncomputable def v33773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 33 ⟨7, 48831, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33774. -/
noncomputable def v33774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 34 ⟨7, 48831, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33775. -/
noncomputable def v33775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 35 ⟨7, 48831, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33776. -/
noncomputable def v33776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 36 ⟨7, 48831, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33777. -/
noncomputable def v33777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 37 ⟨7, 48831, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33778. -/
noncomputable def v33778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 38 ⟨7, 48831, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33779. -/
noncomputable def v33779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 39 ⟨7, 48831, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33780. -/
noncomputable def v33780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 40 ⟨7, 48831, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33781. -/
noncomputable def v33781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 41 ⟨7, 48831, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33782. -/
noncomputable def v33782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 42 ⟨7, 48831, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33783. -/
noncomputable def v33783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 43 ⟨7, 48831, 3, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33784. -/
noncomputable def v33784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 44 ⟨7, 48831, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33785. -/
noncomputable def v33785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 45 ⟨7, 48831, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33786. -/
noncomputable def v33786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 46 ⟨7, 48831, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33787. -/
noncomputable def v33787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 47 ⟨7, 48831, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33788. -/
noncomputable def v33788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 48 ⟨7, 48831, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33789. -/
noncomputable def v33789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 49 ⟨7, 48831, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33790. -/
noncomputable def v33790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 50 ⟨7, 48831, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33791. -/
noncomputable def v33791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 51 ⟨7, 48831, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33792. -/
noncomputable def v33792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 52 ⟨7, 48831, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33793. -/
noncomputable def v33793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 53 ⟨7, 48831, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33794. -/
noncomputable def v33794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 54 ⟨7, 48831, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33795. -/
noncomputable def v33795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 55 ⟨7, 48831, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33796. -/
noncomputable def v33796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 56 ⟨7, 48831, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33797. -/
noncomputable def v33797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 57 ⟨7, 48831, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33798. -/
noncomputable def v33798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 58 ⟨7, 48831, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33799. -/
noncomputable def v33799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 59 ⟨7, 48831, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33800. -/
noncomputable def v33800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 60 ⟨7, 48831, 5, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33801. -/
noncomputable def v33801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 61 ⟨7, 48831, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33802. -/
noncomputable def v33802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 62 ⟨7, 48831, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33803. -/
noncomputable def v33803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 63 ⟨7, 48831, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33804. -/
noncomputable def v33804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 64 ⟨7, 48831, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33805. -/
noncomputable def v33805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 65 ⟨7, 48831, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33806. -/
noncomputable def v33806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 66 ⟨7, 48831, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33807. -/
noncomputable def v33807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 67 ⟨7, 48831, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33808. -/
noncomputable def v33808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 68 ⟨7, 48831, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33809. -/
noncomputable def v33809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 69 ⟨7, 48831, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33810. -/
noncomputable def v33810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 70 ⟨7, 48831, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33811. -/
noncomputable def v33811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 71 ⟨7, 48831, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33812. -/
noncomputable def v33812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 72 ⟨7, 48831, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33813. -/
noncomputable def v33813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 73 ⟨7, 48831, 9, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33814. -/
noncomputable def v33814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 74 ⟨7, 48831, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33815. -/
noncomputable def v33815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 75 ⟨7, 48831, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33816. -/
noncomputable def v33816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 76 ⟨7, 48831, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33817. -/
noncomputable def v33817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 77 ⟨7, 48831, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33818. -/
noncomputable def v33818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 78 ⟨7, 48831, 10, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33819. -/
noncomputable def v33819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 79 ⟨7, 48831, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33820. -/
noncomputable def v33820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 80 ⟨7, 48831, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33821. -/
noncomputable def v33821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 81 ⟨7, 48831, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33822. -/
noncomputable def v33822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 82 ⟨7, 48831, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33823. -/
noncomputable def v33823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 83 ⟨7, 48831, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33824. -/
noncomputable def v33824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 84 ⟨7, 48831, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33825. -/
noncomputable def v33825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 85 ⟨7, 48831, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33826. -/
noncomputable def v33826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 86 ⟨7, 48831, 12, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33827. -/
noncomputable def v33827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 87 ⟨7, 48831, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33828. -/
noncomputable def v33828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 88 ⟨7, 48831, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33829. -/
noncomputable def v33829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 89 ⟨7, 48831, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33830. -/
noncomputable def v33830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48831 group7_48831_valid 90 ⟨7, 48831, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
end EN.Certificate.SharedKeys
