/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The verified pattern and serialization equality for canonical key entry 08137. -/
noncomputable def v08137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 0 ⟨6, 1023, 0, 0, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08138. -/
noncomputable def v08138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 1 ⟨6, 1023, 0, 0, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08139. -/
noncomputable def v08139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 2 ⟨6, 1023, 0, 0, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08140. -/
noncomputable def v08140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 3 ⟨6, 1023, 0, 0, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08141. -/
noncomputable def v08141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 4 ⟨6, 1023, 0, 1, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08142. -/
noncomputable def v08142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 5 ⟨6, 1023, 0, 1, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08143. -/
noncomputable def v08143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 6 ⟨6, 1023, 0, 1, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08144. -/
noncomputable def v08144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 7 ⟨6, 1023, 0, 1, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08145. -/
noncomputable def v08145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 8 ⟨6, 1023, 0, 1, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08146. -/
noncomputable def v08146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 9 ⟨6, 1023, 0, 1, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08147. -/
noncomputable def v08147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 10 ⟨6, 1023, 0, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08148. -/
noncomputable def v08148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 11 ⟨6, 1023, 0, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08149. -/
noncomputable def v08149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 12 ⟨6, 1023, 0, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08150. -/
noncomputable def v08150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 13 ⟨6, 1023, 0, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08151. -/
noncomputable def v08151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 14 ⟨6, 1023, 0, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08152. -/
noncomputable def v08152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 15 ⟨6, 1023, 0, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08153. -/
noncomputable def v08153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 16 ⟨6, 1023, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08154. -/
noncomputable def v08154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 17 ⟨6, 1023, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08155. -/
noncomputable def v08155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 18 ⟨6, 1023, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08156. -/
noncomputable def v08156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 19 ⟨6, 1023, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08157. -/
noncomputable def v08157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 20 ⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08158. -/
noncomputable def v08158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 21 ⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08159. -/
noncomputable def v08159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 22 ⟨6, 1023, 1, 1, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08160. -/
noncomputable def v08160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 23 ⟨6, 1023, 1, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08161. -/
noncomputable def v08161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 24 ⟨6, 1023, 1, 1, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08162. -/
noncomputable def v08162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 25 ⟨6, 1023, 1, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08163. -/
noncomputable def v08163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 26 ⟨6, 1023, 1, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08164. -/
noncomputable def v08164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 27 ⟨6, 1023, 1, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08165. -/
noncomputable def v08165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 28 ⟨6, 1023, 1, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08166. -/
noncomputable def v08166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 29 ⟨6, 1023, 1, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08167. -/
noncomputable def v08167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 30 ⟨6, 1023, 1, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08168. -/
noncomputable def v08168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 31 ⟨6, 1023, 1, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08169. -/
noncomputable def v08169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 32 ⟨6, 1023, 1, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08170. -/
noncomputable def v08170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 33 ⟨6, 1023, 1, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08171. -/
noncomputable def v08171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 34 ⟨6, 1023, 1, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08172. -/
noncomputable def v08172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 35 ⟨6, 1023, 1, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08173. -/
noncomputable def v08173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 36 ⟨6, 1023, 1, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08174. -/
noncomputable def v08174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 37 ⟨6, 1023, 1, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08175. -/
noncomputable def v08175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 38 ⟨6, 1023, 1, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08176. -/
noncomputable def v08176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 39 ⟨6, 1023, 1, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08177. -/
noncomputable def v08177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 40 ⟨6, 1023, 1, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08178. -/
noncomputable def v08178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 41 ⟨6, 1023, 1, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08179. -/
noncomputable def v08179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 42 ⟨6, 1023, 1, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08180. -/
noncomputable def v08180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 43 ⟨6, 1023, 1, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08181. -/
noncomputable def v08181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 44 ⟨6, 1023, 1, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08182. -/
noncomputable def v08182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 45 ⟨6, 1023, 1, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08183. -/
noncomputable def v08183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 46 ⟨6, 1023, 1, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08184. -/
noncomputable def v08184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 47 ⟨6, 1023, 1, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08185. -/
noncomputable def v08185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 48 ⟨6, 1023, 1, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08186. -/
noncomputable def v08186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 49 ⟨6, 1023, 1, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08187. -/
noncomputable def v08187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 50 ⟨6, 1023, 1, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08188. -/
noncomputable def v08188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 51 ⟨6, 1023, 1, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08189. -/
noncomputable def v08189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 52 ⟨6, 1023, 1, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08190. -/
noncomputable def v08190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 53 ⟨6, 1023, 1, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08191. -/
noncomputable def v08191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 54 ⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08192. -/
noncomputable def v08192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 55 ⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08193. -/
noncomputable def v08193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 56 ⟨6, 1023, 1, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08194. -/
noncomputable def v08194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 57 ⟨6, 1023, 1, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08195. -/
noncomputable def v08195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 58 ⟨6, 1023, 1, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08196. -/
noncomputable def v08196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 59 ⟨6, 1023, 1, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08197. -/
noncomputable def v08197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 60 ⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08198. -/
noncomputable def v08198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 61 ⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08199. -/
noncomputable def v08199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 62 ⟨6, 1023, 3, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08200. -/
noncomputable def v08200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 63 ⟨6, 1023, 3, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08201. -/
noncomputable def v08201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 64 ⟨6, 1023, 3, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08202. -/
noncomputable def v08202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 65 ⟨6, 1023, 3, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08203. -/
noncomputable def v08203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 66 ⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08204. -/
noncomputable def v08204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 67 ⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08205. -/
noncomputable def v08205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 68 ⟨6, 1023, 3, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08206. -/
noncomputable def v08206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 69 ⟨6, 1023, 3, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08207. -/
noncomputable def v08207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 70 ⟨6, 1023, 3, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08208. -/
noncomputable def v08208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 71 ⟨6, 1023, 3, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08209. -/
noncomputable def v08209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 72 ⟨6, 1023, 3, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08210. -/
noncomputable def v08210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 73 ⟨6, 1023, 3, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08211. -/
noncomputable def v08211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 74 ⟨6, 1023, 3, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08212. -/
noncomputable def v08212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 75 ⟨6, 1023, 3, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08213. -/
noncomputable def v08213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 76 ⟨6, 1023, 3, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08214. -/
noncomputable def v08214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 77 ⟨6, 1023, 3, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08215. -/
noncomputable def v08215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 78 ⟨6, 1023, 3, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08216. -/
noncomputable def v08216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 79 ⟨6, 1023, 3, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08217. -/
noncomputable def v08217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 80 ⟨6, 1023, 3, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08218. -/
noncomputable def v08218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 81 ⟨6, 1023, 3, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08219. -/
noncomputable def v08219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 82 ⟨6, 1023, 3, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08220. -/
noncomputable def v08220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 83 ⟨6, 1023, 3, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08221. -/
noncomputable def v08221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 84 ⟨6, 1023, 3, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08222. -/
noncomputable def v08222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 85 ⟨6, 1023, 3, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08223. -/
noncomputable def v08223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 86 ⟨6, 1023, 9, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08224. -/
noncomputable def v08224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 87 ⟨6, 1023, 9, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08225. -/
noncomputable def v08225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 88 ⟨6, 1023, 9, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08226. -/
noncomputable def v08226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1023
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid 89 ⟨6, 1023, 9, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08227. -/
noncomputable def v08227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 0 ⟨6, 1749, 0, 0, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08228. -/
noncomputable def v08228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 1 ⟨6, 1749, 0, 0, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08229. -/
noncomputable def v08229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 2 ⟨6, 1749, 0, 0, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08230. -/
noncomputable def v08230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 3 ⟨6, 1749, 0, 0, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08231. -/
noncomputable def v08231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 4 ⟨6, 1749, 0, 0, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08232. -/
noncomputable def v08232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 5 ⟨6, 1749, 0, 0, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08233. -/
noncomputable def v08233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 6 ⟨6, 1749, 0, 0, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08234. -/
noncomputable def v08234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 7 ⟨6, 1749, 0, 2, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08235. -/
noncomputable def v08235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 8 ⟨6, 1749, 0, 2, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08236. -/
noncomputable def v08236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 9 ⟨6, 1749, 0, 2, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08237. -/
noncomputable def v08237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 10 ⟨6, 1749, 0, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08238. -/
noncomputable def v08238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 11 ⟨6, 1749, 0, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08239. -/
noncomputable def v08239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 12 ⟨6, 1749, 0, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08240. -/
noncomputable def v08240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 13 ⟨6, 1749, 0, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08241. -/
noncomputable def v08241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 14 ⟨6, 1749, 0, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08242. -/
noncomputable def v08242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 15 ⟨6, 1749, 0, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08243. -/
noncomputable def v08243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 16 ⟨6, 1749, 0, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08244. -/
noncomputable def v08244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 17 ⟨6, 1749, 0, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08245. -/
noncomputable def v08245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 18 ⟨6, 1749, 0, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08246. -/
noncomputable def v08246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 19 ⟨6, 1749, 0, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08247. -/
noncomputable def v08247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 20 ⟨6, 1749, 0, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08248. -/
noncomputable def v08248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 21 ⟨6, 1749, 0, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08249. -/
noncomputable def v08249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 22 ⟨6, 1749, 0, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08250. -/
noncomputable def v08250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 23 ⟨6, 1749, 0, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08251. -/
noncomputable def v08251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 24 ⟨6, 1749, 0, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08252. -/
noncomputable def v08252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 25 ⟨6, 1749, 0, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08253. -/
noncomputable def v08253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 26 ⟨6, 1749, 0, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08254. -/
noncomputable def v08254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 27 ⟨6, 1749, 0, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08255. -/
noncomputable def v08255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 28 ⟨6, 1749, 0, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08256. -/
noncomputable def v08256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 29 ⟨6, 1749, 0, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08257. -/
noncomputable def v08257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 30 ⟨6, 1749, 0, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08258. -/
noncomputable def v08258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 31 ⟨6, 1749, 0, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08259. -/
noncomputable def v08259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 32 ⟨6, 1749, 0, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08260. -/
noncomputable def v08260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 33 ⟨6, 1749, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08261. -/
noncomputable def v08261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 34 ⟨6, 1749, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08262. -/
noncomputable def v08262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 35 ⟨6, 1749, 0, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08263. -/
noncomputable def v08263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 36 ⟨6, 1749, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08264. -/
noncomputable def v08264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 37 ⟨6, 1749, 0, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08265. -/
noncomputable def v08265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 38 ⟨6, 1749, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08266. -/
noncomputable def v08266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 39 ⟨6, 1749, 0, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08267. -/
noncomputable def v08267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 40 ⟨6, 1749, 0, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08268. -/
noncomputable def v08268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 41 ⟨6, 1749, 0, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08269. -/
noncomputable def v08269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 42 ⟨6, 1749, 0, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08270. -/
noncomputable def v08270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 43 ⟨6, 1749, 0, 10, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08271. -/
noncomputable def v08271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 44 ⟨6, 1749, 0, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08272. -/
noncomputable def v08272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 45 ⟨6, 1749, 0, 10, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08273. -/
noncomputable def v08273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 46 ⟨6, 1749, 0, 10, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08274. -/
noncomputable def v08274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 47 ⟨6, 1749, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08275. -/
noncomputable def v08275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 48 ⟨6, 1749, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08276. -/
noncomputable def v08276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 49 ⟨6, 1749, 4, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08277. -/
noncomputable def v08277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 50 ⟨6, 1749, 4, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08278. -/
noncomputable def v08278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 51 ⟨6, 1749, 4, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08279. -/
noncomputable def v08279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 52 ⟨6, 1749, 4, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08280. -/
noncomputable def v08280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 53 ⟨6, 1749, 4, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08281. -/
noncomputable def v08281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 54 ⟨6, 1749, 4, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08282. -/
noncomputable def v08282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 55 ⟨6, 1749, 4, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08283. -/
noncomputable def v08283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 56 ⟨6, 1749, 4, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08284. -/
noncomputable def v08284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 57 ⟨6, 1749, 4, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08285. -/
noncomputable def v08285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 58 ⟨6, 1749, 4, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08286. -/
noncomputable def v08286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 59 ⟨6, 1749, 4, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08287. -/
noncomputable def v08287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 60 ⟨6, 1749, 4, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08288. -/
noncomputable def v08288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 61 ⟨6, 1749, 4, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08289. -/
noncomputable def v08289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 62 ⟨6, 1749, 4, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08290. -/
noncomputable def v08290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 63 ⟨6, 1749, 4, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08291. -/
noncomputable def v08291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 64 ⟨6, 1749, 4, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08292. -/
noncomputable def v08292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 65 ⟨6, 1749, 4, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08293. -/
noncomputable def v08293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 66 ⟨6, 1749, 4, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08294. -/
noncomputable def v08294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 67 ⟨6, 1749, 4, 10, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08295. -/
noncomputable def v08295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 68 ⟨6, 1749, 4, 10, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08296. -/
noncomputable def v08296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 69 ⟨6, 1749, 6, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08297. -/
noncomputable def v08297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 70 ⟨6, 1749, 6, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08298. -/
noncomputable def v08298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 71 ⟨6, 1749, 6, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08299. -/
noncomputable def v08299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 72 ⟨6, 1749, 6, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08300. -/
noncomputable def v08300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 73 ⟨6, 1749, 6, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08301. -/
noncomputable def v08301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 74 ⟨6, 1749, 6, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08302. -/
noncomputable def v08302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 75 ⟨6, 1749, 6, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08303. -/
noncomputable def v08303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 76 ⟨6, 1749, 6, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08304. -/
noncomputable def v08304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 77 ⟨6, 1749, 6, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08305. -/
noncomputable def v08305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 78 ⟨6, 1749, 6, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08306. -/
noncomputable def v08306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 79 ⟨6, 1749, 6, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08307. -/
noncomputable def v08307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 80 ⟨6, 1749, 6, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08308. -/
noncomputable def v08308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 81 ⟨6, 1749, 6, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08309. -/
noncomputable def v08309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 82 ⟨6, 1749, 6, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08310. -/
noncomputable def v08310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 83 ⟨6, 1749, 6, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08311. -/
noncomputable def v08311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 84 ⟨6, 1749, 6, 10, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08312. -/
noncomputable def v08312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 85 ⟨6, 1749, 6, 10, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08313. -/
noncomputable def v08313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 86 ⟨6, 1749, 7, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08314. -/
noncomputable def v08314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 87 ⟨6, 1749, 7, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08315. -/
noncomputable def v08315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 88 ⟨6, 1749, 7, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08316. -/
noncomputable def v08316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 89 ⟨6, 1749, 7, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08317. -/
noncomputable def v08317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 90 ⟨6, 1749, 7, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08318. -/
noncomputable def v08318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 91 ⟨6, 1749, 7, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08319. -/
noncomputable def v08319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 92 ⟨6, 1749, 7, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08320. -/
noncomputable def v08320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 93 ⟨6, 1749, 7, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08321. -/
noncomputable def v08321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 94 ⟨6, 1749, 7, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08322. -/
noncomputable def v08322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 95 ⟨6, 1749, 7, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08323. -/
noncomputable def v08323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 96 ⟨6, 1749, 7, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08324. -/
noncomputable def v08324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 97 ⟨6, 1749, 7, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08325. -/
noncomputable def v08325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 98 ⟨6, 1749, 7, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08326. -/
noncomputable def v08326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 99 ⟨6, 1749, 7, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08327. -/
noncomputable def v08327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 100 ⟨6, 1749, 7, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08328. -/
noncomputable def v08328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 101 ⟨6, 1749, 7, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08329. -/
noncomputable def v08329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 102 ⟨6, 1749, 7, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08330. -/
noncomputable def v08330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 103 ⟨6, 1749, 7, 10, #[0, 1, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08331. -/
noncomputable def v08331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 104 ⟨6, 1749, 7, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08332. -/
noncomputable def v08332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 105 ⟨6, 1749, 10, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08333. -/
noncomputable def v08333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 106 ⟨6, 1749, 10, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08334. -/
noncomputable def v08334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 107 ⟨6, 1749, 10, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08335. -/
noncomputable def v08335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 108 ⟨6, 1749, 10, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08336. -/
noncomputable def v08336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1749
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid 109 ⟨6, 1749, 10, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08337. -/
noncomputable def v08337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 0 ⟨6, 1751, 0, 0, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08338. -/
noncomputable def v08338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 1 ⟨6, 1751, 0, 0, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08339. -/
noncomputable def v08339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 2 ⟨6, 1751, 0, 0, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08340. -/
noncomputable def v08340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 3 ⟨6, 1751, 0, 0, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08341. -/
noncomputable def v08341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 4 ⟨6, 1751, 0, 0, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08342. -/
noncomputable def v08342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 5 ⟨6, 1751, 0, 0, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08343. -/
noncomputable def v08343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 6 ⟨6, 1751, 0, 0, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08344. -/
noncomputable def v08344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 7 ⟨6, 1751, 0, 1, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08345. -/
noncomputable def v08345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 8 ⟨6, 1751, 0, 1, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08346. -/
noncomputable def v08346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 9 ⟨6, 1751, 0, 1, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08347. -/
noncomputable def v08347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 10 ⟨6, 1751, 0, 1, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08348. -/
noncomputable def v08348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 11 ⟨6, 1751, 0, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08349. -/
noncomputable def v08349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 12 ⟨6, 1751, 0, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08350. -/
noncomputable def v08350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 13 ⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08351. -/
noncomputable def v08351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 14 ⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08352. -/
noncomputable def v08352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 15 ⟨6, 1751, 0, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08353. -/
noncomputable def v08353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 16 ⟨6, 1751, 0, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08354. -/
noncomputable def v08354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 17 ⟨6, 1751, 0, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08355. -/
noncomputable def v08355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 18 ⟨6, 1751, 0, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08356. -/
noncomputable def v08356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 19 ⟨6, 1751, 0, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08357. -/
noncomputable def v08357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 20 ⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08358. -/
noncomputable def v08358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 21 ⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08359. -/
noncomputable def v08359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 22 ⟨6, 1751, 0, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08360. -/
noncomputable def v08360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 23 ⟨6, 1751, 0, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08361. -/
noncomputable def v08361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 24 ⟨6, 1751, 0, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08362. -/
noncomputable def v08362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 25 ⟨6, 1751, 0, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08363. -/
noncomputable def v08363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 26 ⟨6, 1751, 0, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08364. -/
noncomputable def v08364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 27 ⟨6, 1751, 0, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08365. -/
noncomputable def v08365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 28 ⟨6, 1751, 0, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08366. -/
noncomputable def v08366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 29 ⟨6, 1751, 0, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08367. -/
noncomputable def v08367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 30 ⟨6, 1751, 0, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08368. -/
noncomputable def v08368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 31 ⟨6, 1751, 0, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08369. -/
noncomputable def v08369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 32 ⟨6, 1751, 0, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08370. -/
noncomputable def v08370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 33 ⟨6, 1751, 0, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08371. -/
noncomputable def v08371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 34 ⟨6, 1751, 0, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08372. -/
noncomputable def v08372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 35 ⟨6, 1751, 0, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08373. -/
noncomputable def v08373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 36 ⟨6, 1751, 0, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08374. -/
noncomputable def v08374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 37 ⟨6, 1751, 0, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08375. -/
noncomputable def v08375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 38 ⟨6, 1751, 0, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08376. -/
noncomputable def v08376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 39 ⟨6, 1751, 0, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08377. -/
noncomputable def v08377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 40 ⟨6, 1751, 0, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08378. -/
noncomputable def v08378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 41 ⟨6, 1751, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08379. -/
noncomputable def v08379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 42 ⟨6, 1751, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08380. -/
noncomputable def v08380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 43 ⟨6, 1751, 0, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08381. -/
noncomputable def v08381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 44 ⟨6, 1751, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08382. -/
noncomputable def v08382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 45 ⟨6, 1751, 0, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08383. -/
noncomputable def v08383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 46 ⟨6, 1751, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08384. -/
noncomputable def v08384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 47 ⟨6, 1751, 0, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08385. -/
noncomputable def v08385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 48 ⟨6, 1751, 0, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08386. -/
noncomputable def v08386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 49 ⟨6, 1751, 0, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08387. -/
noncomputable def v08387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 50 ⟨6, 1751, 0, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08388. -/
noncomputable def v08388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 51 ⟨6, 1751, 0, 10, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08389. -/
noncomputable def v08389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 52 ⟨6, 1751, 0, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08390. -/
noncomputable def v08390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 53 ⟨6, 1751, 0, 10, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08391. -/
noncomputable def v08391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 54 ⟨6, 1751, 0, 10, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08392. -/
noncomputable def v08392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 55 ⟨6, 1751, 2, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08393. -/
noncomputable def v08393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 56 ⟨6, 1751, 2, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08394. -/
noncomputable def v08394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 57 ⟨6, 1751, 2, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08395. -/
noncomputable def v08395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 58 ⟨6, 1751, 2, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08396. -/
noncomputable def v08396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 59 ⟨6, 1751, 2, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08397. -/
noncomputable def v08397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 60 ⟨6, 1751, 2, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08398. -/
noncomputable def v08398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 61 ⟨6, 1751, 2, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08399. -/
noncomputable def v08399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 62 ⟨6, 1751, 2, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08400. -/
noncomputable def v08400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 63 ⟨6, 1751, 2, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08401. -/
noncomputable def v08401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 64 ⟨6, 1751, 2, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08402. -/
noncomputable def v08402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 65 ⟨6, 1751, 2, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08403. -/
noncomputable def v08403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 66 ⟨6, 1751, 2, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08404. -/
noncomputable def v08404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 67 ⟨6, 1751, 2, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08405. -/
noncomputable def v08405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 68 ⟨6, 1751, 2, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08406. -/
noncomputable def v08406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 69 ⟨6, 1751, 2, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08407. -/
noncomputable def v08407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 70 ⟨6, 1751, 2, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08408. -/
noncomputable def v08408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 71 ⟨6, 1751, 2, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08409. -/
noncomputable def v08409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 72 ⟨6, 1751, 2, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08410. -/
noncomputable def v08410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 73 ⟨6, 1751, 2, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08411. -/
noncomputable def v08411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 74 ⟨6, 1751, 2, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08412. -/
noncomputable def v08412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 75 ⟨6, 1751, 2, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08413. -/
noncomputable def v08413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 76 ⟨6, 1751, 2, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08414. -/
noncomputable def v08414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 77 ⟨6, 1751, 2, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08415. -/
noncomputable def v08415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 78 ⟨6, 1751, 2, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08416. -/
noncomputable def v08416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 79 ⟨6, 1751, 2, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08417. -/
noncomputable def v08417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 80 ⟨6, 1751, 2, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08418. -/
noncomputable def v08418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 81 ⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08419. -/
noncomputable def v08419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 82 ⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08420. -/
noncomputable def v08420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 83 ⟨6, 1751, 4, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08421. -/
noncomputable def v08421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 84 ⟨6, 1751, 4, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08422. -/
noncomputable def v08422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 85 ⟨6, 1751, 4, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08423. -/
noncomputable def v08423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 86 ⟨6, 1751, 4, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08424. -/
noncomputable def v08424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 87 ⟨6, 1751, 4, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08425. -/
noncomputable def v08425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 88 ⟨6, 1751, 4, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08426. -/
noncomputable def v08426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 89 ⟨6, 1751, 4, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08427. -/
noncomputable def v08427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 90 ⟨6, 1751, 4, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08428. -/
noncomputable def v08428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 91 ⟨6, 1751, 4, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08429. -/
noncomputable def v08429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 92 ⟨6, 1751, 4, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08430. -/
noncomputable def v08430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 93 ⟨6, 1751, 4, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08431. -/
noncomputable def v08431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 94 ⟨6, 1751, 4, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08432. -/
noncomputable def v08432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 95 ⟨6, 1751, 4, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08433. -/
noncomputable def v08433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 96 ⟨6, 1751, 4, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08434. -/
noncomputable def v08434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 97 ⟨6, 1751, 4, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08435. -/
noncomputable def v08435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 98 ⟨6, 1751, 4, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08436. -/
noncomputable def v08436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 99 ⟨6, 1751, 4, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08437. -/
noncomputable def v08437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 100 ⟨6, 1751, 4, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08438. -/
noncomputable def v08438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 101 ⟨6, 1751, 6, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08439. -/
noncomputable def v08439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 102 ⟨6, 1751, 6, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08440. -/
noncomputable def v08440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 103 ⟨6, 1751, 6, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08441. -/
noncomputable def v08441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 104 ⟨6, 1751, 6, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08442. -/
noncomputable def v08442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 105 ⟨6, 1751, 6, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08443. -/
noncomputable def v08443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 106 ⟨6, 1751, 6, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08444. -/
noncomputable def v08444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 107 ⟨6, 1751, 6, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08445. -/
noncomputable def v08445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 108 ⟨6, 1751, 6, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08446. -/
noncomputable def v08446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 109 ⟨6, 1751, 6, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08447. -/
noncomputable def v08447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 110 ⟨6, 1751, 6, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08448. -/
noncomputable def v08448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 111 ⟨6, 1751, 6, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08449. -/
noncomputable def v08449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 112 ⟨6, 1751, 6, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08450. -/
noncomputable def v08450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 113 ⟨6, 1751, 6, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08451. -/
noncomputable def v08451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 114 ⟨6, 1751, 6, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08452. -/
noncomputable def v08452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 115 ⟨6, 1751, 6, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08453. -/
noncomputable def v08453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 116 ⟨6, 1751, 6, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08454. -/
noncomputable def v08454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 117 ⟨6, 1751, 6, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08455. -/
noncomputable def v08455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 118 ⟨6, 1751, 6, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08456. -/
noncomputable def v08456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 119 ⟨6, 1751, 6, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08457. -/
noncomputable def v08457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 120 ⟨6, 1751, 6, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08458. -/
noncomputable def v08458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 121 ⟨6, 1751, 6, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08459. -/
noncomputable def v08459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 122 ⟨6, 1751, 6, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08460. -/
noncomputable def v08460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 123 ⟨6, 1751, 6, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08461. -/
noncomputable def v08461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 124 ⟨6, 1751, 6, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08462. -/
noncomputable def v08462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 125 ⟨6, 1751, 6, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08463. -/
noncomputable def v08463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 126 ⟨6, 1751, 6, 10, #[0, 1, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08464. -/
noncomputable def v08464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 127 ⟨6, 1751, 6, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08465. -/
noncomputable def v08465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 128 ⟨6, 1751, 7, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08466. -/
noncomputable def v08466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 129 ⟨6, 1751, 7, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08467. -/
noncomputable def v08467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 130 ⟨6, 1751, 7, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08468. -/
noncomputable def v08468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 131 ⟨6, 1751, 7, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08469. -/
noncomputable def v08469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 132 ⟨6, 1751, 7, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08470. -/
noncomputable def v08470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 133 ⟨6, 1751, 7, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08471. -/
noncomputable def v08471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 134 ⟨6, 1751, 7, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08472. -/
noncomputable def v08472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 135 ⟨6, 1751, 7, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08473. -/
noncomputable def v08473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 136 ⟨6, 1751, 7, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08474. -/
noncomputable def v08474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 137 ⟨6, 1751, 7, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08475. -/
noncomputable def v08475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 138 ⟨6, 1751, 7, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08476. -/
noncomputable def v08476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 139 ⟨6, 1751, 7, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08477. -/
noncomputable def v08477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1751
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid 140 ⟨6, 1751, 7, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08478. -/
noncomputable def v08478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 0 ⟨6, 1759, 0, 0, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08479. -/
noncomputable def v08479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 1 ⟨6, 1759, 0, 0, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08480. -/
noncomputable def v08480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 2 ⟨6, 1759, 0, 0, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08481. -/
noncomputable def v08481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 3 ⟨6, 1759, 0, 0, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08482. -/
noncomputable def v08482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 4 ⟨6, 1759, 0, 0, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08483. -/
noncomputable def v08483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 5 ⟨6, 1759, 0, 0, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08484. -/
noncomputable def v08484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 6 ⟨6, 1759, 0, 1, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08485. -/
noncomputable def v08485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 7 ⟨6, 1759, 0, 1, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08486. -/
noncomputable def v08486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 8 ⟨6, 1759, 0, 1, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08487. -/
noncomputable def v08487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 9 ⟨6, 1759, 0, 1, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08488. -/
noncomputable def v08488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 10 ⟨6, 1759, 0, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08489. -/
noncomputable def v08489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 11 ⟨6, 1759, 0, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08490. -/
noncomputable def v08490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 12 ⟨6, 1759, 0, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08491. -/
noncomputable def v08491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 13 ⟨6, 1759, 0, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08492. -/
noncomputable def v08492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 14 ⟨6, 1759, 0, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08493. -/
noncomputable def v08493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 15 ⟨6, 1759, 0, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08494. -/
noncomputable def v08494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 16 ⟨6, 1759, 0, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08495. -/
noncomputable def v08495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 17 ⟨6, 1759, 0, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08496. -/
noncomputable def v08496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 18 ⟨6, 1759, 0, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08497. -/
noncomputable def v08497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 19 ⟨6, 1759, 0, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08498. -/
noncomputable def v08498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 20 ⟨6, 1759, 0, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08499. -/
noncomputable def v08499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 21 ⟨6, 1759, 0, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08500. -/
noncomputable def v08500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 22 ⟨6, 1759, 0, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08501. -/
noncomputable def v08501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 23 ⟨6, 1759, 0, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08502. -/
noncomputable def v08502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 24 ⟨6, 1759, 0, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08503. -/
noncomputable def v08503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 25 ⟨6, 1759, 0, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08504. -/
noncomputable def v08504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 26 ⟨6, 1759, 0, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08505. -/
noncomputable def v08505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 27 ⟨6, 1759, 0, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08506. -/
noncomputable def v08506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 28 ⟨6, 1759, 0, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08507. -/
noncomputable def v08507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 29 ⟨6, 1759, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08508. -/
noncomputable def v08508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 30 ⟨6, 1759, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08509. -/
noncomputable def v08509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 31 ⟨6, 1759, 0, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08510. -/
noncomputable def v08510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 32 ⟨6, 1759, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08511. -/
noncomputable def v08511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 33 ⟨6, 1759, 0, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08512. -/
noncomputable def v08512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 34 ⟨6, 1759, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08513. -/
noncomputable def v08513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 35 ⟨6, 1759, 0, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08514. -/
noncomputable def v08514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 36 ⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08515. -/
noncomputable def v08515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 37 ⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08516. -/
noncomputable def v08516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 38 ⟨6, 1759, 4, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08517. -/
noncomputable def v08517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 39 ⟨6, 1759, 4, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08518. -/
noncomputable def v08518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 40 ⟨6, 1759, 4, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08519. -/
noncomputable def v08519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 41 ⟨6, 1759, 4, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08520. -/
noncomputable def v08520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 42 ⟨6, 1759, 4, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08521. -/
noncomputable def v08521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 43 ⟨6, 1759, 4, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08522. -/
noncomputable def v08522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 44 ⟨6, 1759, 4, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08523. -/
noncomputable def v08523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 45 ⟨6, 1759, 6, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08524. -/
noncomputable def v08524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 46 ⟨6, 1759, 6, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08525. -/
noncomputable def v08525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 47 ⟨6, 1759, 6, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08526. -/
noncomputable def v08526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 48 ⟨6, 1759, 6, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08527. -/
noncomputable def v08527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 49 ⟨6, 1759, 6, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08528. -/
noncomputable def v08528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 50 ⟨6, 1759, 6, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08529. -/
noncomputable def v08529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 51 ⟨6, 1759, 6, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08530. -/
noncomputable def v08530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 52 ⟨6, 1759, 6, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08531. -/
noncomputable def v08531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 53 ⟨6, 1759, 6, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08532. -/
noncomputable def v08532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 54 ⟨6, 1759, 6, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08533. -/
noncomputable def v08533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 55 ⟨6, 1759, 6, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08534. -/
noncomputable def v08534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 56 ⟨6, 1759, 6, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08535. -/
noncomputable def v08535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 57 ⟨6, 1759, 6, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08536. -/
noncomputable def v08536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 58 ⟨6, 1759, 6, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08537. -/
noncomputable def v08537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1759
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid 59 ⟨6, 1759, 6, 10, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08538. -/
noncomputable def v08538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 0 ⟨6, 1780, 2, 2, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08539. -/
noncomputable def v08539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 1 ⟨6, 1780, 2, 2, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08540. -/
noncomputable def v08540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 2 ⟨6, 1780, 2, 2, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08541. -/
noncomputable def v08541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 3 ⟨6, 1780, 2, 2, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08542. -/
noncomputable def v08542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 4 ⟨6, 1780, 2, 2, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08543. -/
noncomputable def v08543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 5 ⟨6, 1780, 2, 2, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08544. -/
noncomputable def v08544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 6 ⟨6, 1780, 2, 4, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08545. -/
noncomputable def v08545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 7 ⟨6, 1780, 2, 4, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08546. -/
noncomputable def v08546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 8 ⟨6, 1780, 2, 4, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08547. -/
noncomputable def v08547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 9 ⟨6, 1780, 2, 4, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08548. -/
noncomputable def v08548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 10 ⟨6, 1780, 2, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08549. -/
noncomputable def v08549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 11 ⟨6, 1780, 2, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08550. -/
noncomputable def v08550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 12 ⟨6, 1780, 2, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08551. -/
noncomputable def v08551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 13 ⟨6, 1780, 2, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08552. -/
noncomputable def v08552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 14 ⟨6, 1780, 2, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08553. -/
noncomputable def v08553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 15 ⟨6, 1780, 2, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08554. -/
noncomputable def v08554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 16 ⟨6, 1780, 2, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08555. -/
noncomputable def v08555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 17 ⟨6, 1780, 2, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08556. -/
noncomputable def v08556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 18 ⟨6, 1780, 2, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08557. -/
noncomputable def v08557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 19 ⟨6, 1780, 2, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08558. -/
noncomputable def v08558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 20 ⟨6, 1780, 2, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08559. -/
noncomputable def v08559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 21 ⟨6, 1780, 2, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08560. -/
noncomputable def v08560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 22 ⟨6, 1780, 2, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08561. -/
noncomputable def v08561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 23 ⟨6, 1780, 2, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08562. -/
noncomputable def v08562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 24 ⟨6, 1780, 2, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08563. -/
noncomputable def v08563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 25 ⟨6, 1780, 2, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08564. -/
noncomputable def v08564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 26 ⟨6, 1780, 2, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08565. -/
noncomputable def v08565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 27 ⟨6, 1780, 2, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08566. -/
noncomputable def v08566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 28 ⟨6, 1780, 2, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08567. -/
noncomputable def v08567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 29 ⟨6, 1780, 2, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08568. -/
noncomputable def v08568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 30 ⟨6, 1780, 2, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08569. -/
noncomputable def v08569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 31 ⟨6, 1780, 2, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08570. -/
noncomputable def v08570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 32 ⟨6, 1780, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08571. -/
noncomputable def v08571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 33 ⟨6, 1780, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08572. -/
noncomputable def v08572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 34 ⟨6, 1780, 4, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08573. -/
noncomputable def v08573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 35 ⟨6, 1780, 4, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08574. -/
noncomputable def v08574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 36 ⟨6, 1780, 4, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08575. -/
noncomputable def v08575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 37 ⟨6, 1780, 4, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08576. -/
noncomputable def v08576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 38 ⟨6, 1780, 4, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08577. -/
noncomputable def v08577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 39 ⟨6, 1780, 4, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08578. -/
noncomputable def v08578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 40 ⟨6, 1780, 4, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08579. -/
noncomputable def v08579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 41 ⟨6, 1780, 4, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08580. -/
noncomputable def v08580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 42 ⟨6, 1780, 4, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08581. -/
noncomputable def v08581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 43 ⟨6, 1780, 4, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08582. -/
noncomputable def v08582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 44 ⟨6, 1780, 4, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08583. -/
noncomputable def v08583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 45 ⟨6, 1780, 4, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08584. -/
noncomputable def v08584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 46 ⟨6, 1780, 4, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08585. -/
noncomputable def v08585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 47 ⟨6, 1780, 4, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08586. -/
noncomputable def v08586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 48 ⟨6, 1780, 4, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08587. -/
noncomputable def v08587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 49 ⟨6, 1780, 4, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08588. -/
noncomputable def v08588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 50 ⟨6, 1780, 4, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08589. -/
noncomputable def v08589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 51 ⟨6, 1780, 4, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08590. -/
noncomputable def v08590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 52 ⟨6, 1780, 4, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08591. -/
noncomputable def v08591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 53 ⟨6, 1780, 4, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08592. -/
noncomputable def v08592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 54 ⟨6, 1780, 4, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08593. -/
noncomputable def v08593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 55 ⟨6, 1780, 4, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08594. -/
noncomputable def v08594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 56 ⟨6, 1780, 4, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08595. -/
noncomputable def v08595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 57 ⟨6, 1780, 4, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08596. -/
noncomputable def v08596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 58 ⟨6, 1780, 5, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08597. -/
noncomputable def v08597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 59 ⟨6, 1780, 5, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08598. -/
noncomputable def v08598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 60 ⟨6, 1780, 5, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08599. -/
noncomputable def v08599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 61 ⟨6, 1780, 5, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08600. -/
noncomputable def v08600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 62 ⟨6, 1780, 5, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08601. -/
noncomputable def v08601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 63 ⟨6, 1780, 5, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08602. -/
noncomputable def v08602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 64 ⟨6, 1780, 5, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08603. -/
noncomputable def v08603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 65 ⟨6, 1780, 5, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08604. -/
noncomputable def v08604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 66 ⟨6, 1780, 5, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08605. -/
noncomputable def v08605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 67 ⟨6, 1780, 5, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08606. -/
noncomputable def v08606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 68 ⟨6, 1780, 5, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08607. -/
noncomputable def v08607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 69 ⟨6, 1780, 5, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08608. -/
noncomputable def v08608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 70 ⟨6, 1780, 5, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08609. -/
noncomputable def v08609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 71 ⟨6, 1780, 5, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08610. -/
noncomputable def v08610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 72 ⟨6, 1780, 5, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08611. -/
noncomputable def v08611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 73 ⟨6, 1780, 5, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08612. -/
noncomputable def v08612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 74 ⟨6, 1780, 5, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08613. -/
noncomputable def v08613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 75 ⟨6, 1780, 5, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08614. -/
noncomputable def v08614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 76 ⟨6, 1780, 5, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08615. -/
noncomputable def v08615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 77 ⟨6, 1780, 5, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08616. -/
noncomputable def v08616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 78 ⟨6, 1780, 6, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08617. -/
noncomputable def v08617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 79 ⟨6, 1780, 6, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08618. -/
noncomputable def v08618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 80 ⟨6, 1780, 6, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08619. -/
noncomputable def v08619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 81 ⟨6, 1780, 6, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08620. -/
noncomputable def v08620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 82 ⟨6, 1780, 6, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08621. -/
noncomputable def v08621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 83 ⟨6, 1780, 6, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08622. -/
noncomputable def v08622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 84 ⟨6, 1780, 6, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08623. -/
noncomputable def v08623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 85 ⟨6, 1780, 6, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08624. -/
noncomputable def v08624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 86 ⟨6, 1780, 6, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08625. -/
noncomputable def v08625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 87 ⟨6, 1780, 6, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08626. -/
noncomputable def v08626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 88 ⟨6, 1780, 6, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08627. -/
noncomputable def v08627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 89 ⟨6, 1780, 6, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08628. -/
noncomputable def v08628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 90 ⟨6, 1780, 6, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08629. -/
noncomputable def v08629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 91 ⟨6, 1780, 6, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08630. -/
noncomputable def v08630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 92 ⟨6, 1780, 6, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08631. -/
noncomputable def v08631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 93 ⟨6, 1780, 6, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08632. -/
noncomputable def v08632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 94 ⟨6, 1780, 6, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08633. -/
noncomputable def v08633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 95 ⟨6, 1780, 6, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08634. -/
noncomputable def v08634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 96 ⟨6, 1780, 6, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08635. -/
noncomputable def v08635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 97 ⟨6, 1780, 6, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08636. -/
noncomputable def v08636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 98 ⟨6, 1780, 6, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08637. -/
noncomputable def v08637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 99 ⟨6, 1780, 6, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08638. -/
noncomputable def v08638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 100 ⟨6, 1780, 6, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08639. -/
noncomputable def v08639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 101 ⟨6, 1780, 6, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08640. -/
noncomputable def v08640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 102 ⟨6, 1780, 6, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08641. -/
noncomputable def v08641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 103 ⟨6, 1780, 6, 10, #[0, 1, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08642. -/
noncomputable def v08642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 104 ⟨6, 1780, 6, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08643. -/
noncomputable def v08643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 105 ⟨6, 1780, 7, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08644. -/
noncomputable def v08644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 106 ⟨6, 1780, 7, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08645. -/
noncomputable def v08645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 107 ⟨6, 1780, 7, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08646. -/
noncomputable def v08646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 108 ⟨6, 1780, 7, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08647. -/
noncomputable def v08647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 109 ⟨6, 1780, 7, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08648. -/
noncomputable def v08648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 110 ⟨6, 1780, 7, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08649. -/
noncomputable def v08649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 111 ⟨6, 1780, 7, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08650. -/
noncomputable def v08650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 112 ⟨6, 1780, 7, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08651. -/
noncomputable def v08651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 113 ⟨6, 1780, 7, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08652. -/
noncomputable def v08652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 114 ⟨6, 1780, 7, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08653. -/
noncomputable def v08653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 115 ⟨6, 1780, 7, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08654. -/
noncomputable def v08654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 116 ⟨6, 1780, 7, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 08655. -/
noncomputable def v08655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys1780
    EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid 117 ⟨6, 1780, 7, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
end EN.Certificate.SharedKeys
