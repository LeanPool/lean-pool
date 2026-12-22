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
/-- The canonical keys on 7 active vertices and adjacency mask 59126. -/
noncomputable def group7Mask59126 : List PatternKey := [⟨7, 59126, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 59126, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59126, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59126, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59126, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59126,
    1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59126, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59126, 1, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59126, 2, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59126, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59126, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 59126, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59126, 2, 15, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 59126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59126, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59126, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59126, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59126,
    4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59126, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59126, 4, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59126, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59126, 13, 14, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 59126, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59126, 15, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩]
theorem group7_59126_valid : ∀ k ∈ group7Mask59126, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (59126 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 35138. -/
noncomputable def v35138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59126 group7_59126_valid 0 ⟨7, 59126, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35139. -/
noncomputable def v35139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59126 group7_59126_valid 1 ⟨7, 59126, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35140. -/
noncomputable def v35140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59126 group7_59126_valid 2 ⟨7, 59126, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35141. -/
noncomputable def v35141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59126 group7_59126_valid 3 ⟨7, 59126, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35142. -/
noncomputable def v35142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59126 group7_59126_valid 4 ⟨7, 59126, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35143. -/
noncomputable def v35143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59126 group7_59126_valid 5 ⟨7, 59126, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35144. -/
noncomputable def v35144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59126 group7_59126_valid 6 ⟨7, 59126, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35145. -/
noncomputable def v35145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59126 group7_59126_valid 7 ⟨7, 59126, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35146. -/
noncomputable def v35146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59126 group7_59126_valid 8 ⟨7, 59126, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35147. -/
noncomputable def v35147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59126 group7_59126_valid 9 ⟨7, 59126, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35148. -/
noncomputable def v35148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59126 group7_59126_valid 10 ⟨7, 59126, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35149. -/
noncomputable def v35149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59126 group7_59126_valid 11 ⟨7, 59126, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35150. -/
noncomputable def v35150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59126 group7_59126_valid 12 ⟨7, 59126, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35151. -/
noncomputable def v35151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59126 group7_59126_valid 13 ⟨7, 59126, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35152. -/
noncomputable def v35152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59126 group7_59126_valid 14 ⟨7, 59126, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35153. -/
noncomputable def v35153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59126 group7_59126_valid 15 ⟨7, 59126, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35154. -/
noncomputable def v35154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59126 group7_59126_valid 16 ⟨7, 59126, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35155. -/
noncomputable def v35155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59126 group7_59126_valid 17 ⟨7, 59126, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35156. -/
noncomputable def v35156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59126 group7_59126_valid 18 ⟨7, 59126, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35157. -/
noncomputable def v35157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59126 group7_59126_valid 19 ⟨7, 59126, 4, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35158. -/
noncomputable def v35158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59126 group7_59126_valid 20 ⟨7, 59126, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35159. -/
noncomputable def v35159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59126 group7_59126_valid 21 ⟨7, 59126, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35160. -/
noncomputable def v35160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59126 group7_59126_valid 22 ⟨7, 59126, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35161. -/
noncomputable def v35161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59126 group7_59126_valid 23 ⟨7, 59126, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35162. -/
noncomputable def v35162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59126 group7_59126_valid 24 ⟨7, 59126, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 59127. -/
noncomputable def group7Mask59127 : List PatternKey := [⟨7, 59127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 59127, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59127, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59127, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59127,
    0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59127, 1, 2,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59127, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59127, 1, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59127, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59127, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 59127, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59127, 1, 15, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 59127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59127, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59127, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59127, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59127,
    2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59127, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59127, 4, 4,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59127, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59127, 4, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59127, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59127, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 59127, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59127, 4, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 59127, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59127, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 59127, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_59127_valid : ∀ k ∈ group7Mask59127, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (59127 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 35163. -/
noncomputable def v35163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59127 group7_59127_valid 0 ⟨7, 59127, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35164. -/
noncomputable def v35164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59127 group7_59127_valid 1 ⟨7, 59127, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35165. -/
noncomputable def v35165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59127 group7_59127_valid 2 ⟨7, 59127, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35166. -/
noncomputable def v35166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59127 group7_59127_valid 3 ⟨7, 59127, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35167. -/
noncomputable def v35167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59127 group7_59127_valid 4 ⟨7, 59127, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35168. -/
noncomputable def v35168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59127 group7_59127_valid 5 ⟨7, 59127, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35169. -/
noncomputable def v35169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59127 group7_59127_valid 6 ⟨7, 59127, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35170. -/
noncomputable def v35170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59127 group7_59127_valid 7 ⟨7, 59127, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35171. -/
noncomputable def v35171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59127 group7_59127_valid 8 ⟨7, 59127, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35172. -/
noncomputable def v35172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59127 group7_59127_valid 9 ⟨7, 59127, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35173. -/
noncomputable def v35173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59127 group7_59127_valid 10 ⟨7, 59127, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35174. -/
noncomputable def v35174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59127 group7_59127_valid 11 ⟨7, 59127, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35175. -/
noncomputable def v35175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59127 group7_59127_valid 12 ⟨7, 59127, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35176. -/
noncomputable def v35176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59127 group7_59127_valid 13 ⟨7, 59127, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35177. -/
noncomputable def v35177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59127 group7_59127_valid 14 ⟨7, 59127, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35178. -/
noncomputable def v35178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59127 group7_59127_valid 15 ⟨7, 59127, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35179. -/
noncomputable def v35179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59127 group7_59127_valid 16 ⟨7, 59127, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35180. -/
noncomputable def v35180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59127 group7_59127_valid 17 ⟨7, 59127, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35181. -/
noncomputable def v35181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59127 group7_59127_valid 18 ⟨7, 59127, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35182. -/
noncomputable def v35182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59127 group7_59127_valid 19 ⟨7, 59127, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35183. -/
noncomputable def v35183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59127 group7_59127_valid 20 ⟨7, 59127, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35184. -/
noncomputable def v35184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59127 group7_59127_valid 21 ⟨7, 59127, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35185. -/
noncomputable def v35185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59127 group7_59127_valid 22 ⟨7, 59127, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35186. -/
noncomputable def v35186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59127 group7_59127_valid 23 ⟨7, 59127, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35187. -/
noncomputable def v35187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59127 group7_59127_valid 24 ⟨7, 59127, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35188. -/
noncomputable def v35188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59127 group7_59127_valid 25 ⟨7, 59127, 4, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35189. -/
noncomputable def v35189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59127 group7_59127_valid 26 ⟨7, 59127, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35190. -/
noncomputable def v35190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59127 group7_59127_valid 27 ⟨7, 59127, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35191. -/
noncomputable def v35191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59127 group7_59127_valid 28 ⟨7, 59127, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35192. -/
noncomputable def v35192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59127 group7_59127_valid 29 ⟨7, 59127, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35193. -/
noncomputable def v35193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59127 group7_59127_valid 30 ⟨7, 59127, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 59130. -/
noncomputable def group7Mask59130 : List PatternKey := [⟨7, 59130, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 59130, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59130, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59130, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59130, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59130,
    1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59130, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59130, 1, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59130, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59130, 3, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59130, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59130, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 59130, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59130, 3, 15, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 59130, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59130, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59130, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59130, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59130,
    4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59130, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59130, 4, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59130, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59130, 13, 14, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 59130, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59130, 15, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩]
theorem group7_59130_valid : ∀ k ∈ group7Mask59130, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (59130 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 35194. -/
noncomputable def v35194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59130 group7_59130_valid 0 ⟨7, 59130, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35195. -/
noncomputable def v35195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59130 group7_59130_valid 1 ⟨7, 59130, 1, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35196. -/
noncomputable def v35196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59130 group7_59130_valid 2 ⟨7, 59130, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35197. -/
noncomputable def v35197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59130 group7_59130_valid 3 ⟨7, 59130, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35198. -/
noncomputable def v35198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59130 group7_59130_valid 4 ⟨7, 59130, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35199. -/
noncomputable def v35199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59130 group7_59130_valid 5 ⟨7, 59130, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35200. -/
noncomputable def v35200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59130 group7_59130_valid 6 ⟨7, 59130, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35201. -/
noncomputable def v35201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59130 group7_59130_valid 7 ⟨7, 59130, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35202. -/
noncomputable def v35202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59130 group7_59130_valid 8 ⟨7, 59130, 3, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35203. -/
noncomputable def v35203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59130 group7_59130_valid 9 ⟨7, 59130, 3, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35204. -/
noncomputable def v35204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59130 group7_59130_valid 10 ⟨7, 59130, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35205. -/
noncomputable def v35205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59130 group7_59130_valid 11 ⟨7, 59130, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35206. -/
noncomputable def v35206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59130 group7_59130_valid 12 ⟨7, 59130, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35207. -/
noncomputable def v35207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59130 group7_59130_valid 13 ⟨7, 59130, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35208. -/
noncomputable def v35208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59130 group7_59130_valid 14 ⟨7, 59130, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35209. -/
noncomputable def v35209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59130 group7_59130_valid 15 ⟨7, 59130, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35210. -/
noncomputable def v35210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59130 group7_59130_valid 16 ⟨7, 59130, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35211. -/
noncomputable def v35211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59130 group7_59130_valid 17 ⟨7, 59130, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35212. -/
noncomputable def v35212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59130 group7_59130_valid 18 ⟨7, 59130, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35213. -/
noncomputable def v35213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59130 group7_59130_valid 19 ⟨7, 59130, 4, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35214. -/
noncomputable def v35214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59130 group7_59130_valid 20 ⟨7, 59130, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35215. -/
noncomputable def v35215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59130 group7_59130_valid 21 ⟨7, 59130, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35216. -/
noncomputable def v35216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59130 group7_59130_valid 22 ⟨7, 59130, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35217. -/
noncomputable def v35217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59130 group7_59130_valid 23 ⟨7, 59130, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35218. -/
noncomputable def v35218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59130 group7_59130_valid 24 ⟨7, 59130, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 59131. -/
noncomputable def group7Mask59131 : List PatternKey := [⟨7, 59131, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 59131, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59131, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131,
    0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 1, 3,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 1, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59131, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 59131, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 1, 15, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 59131, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59131, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131,
    3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 4, 4,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 4, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59131, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 59131, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 4, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 59131, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 59131, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_59131_valid : ∀ k ∈ group7Mask59131, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (59131 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 35219. -/
noncomputable def v35219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59131 group7_59131_valid 0 ⟨7, 59131, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35220. -/
noncomputable def v35220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59131 group7_59131_valid 1 ⟨7, 59131, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35221. -/
noncomputable def v35221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59131 group7_59131_valid 2 ⟨7, 59131, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35222. -/
noncomputable def v35222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59131 group7_59131_valid 3 ⟨7, 59131, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35223. -/
noncomputable def v35223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59131 group7_59131_valid 4 ⟨7, 59131, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35224. -/
noncomputable def v35224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59131 group7_59131_valid 5 ⟨7, 59131, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35225. -/
noncomputable def v35225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59131 group7_59131_valid 6 ⟨7, 59131, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35226. -/
noncomputable def v35226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59131 group7_59131_valid 7 ⟨7, 59131, 1, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35227. -/
noncomputable def v35227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59131 group7_59131_valid 8 ⟨7, 59131, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35228. -/
noncomputable def v35228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59131 group7_59131_valid 9 ⟨7, 59131, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35229. -/
noncomputable def v35229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59131 group7_59131_valid 10 ⟨7, 59131, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35230. -/
noncomputable def v35230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59131 group7_59131_valid 11 ⟨7, 59131, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35231. -/
noncomputable def v35231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59131 group7_59131_valid 12 ⟨7, 59131, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35232. -/
noncomputable def v35232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59131 group7_59131_valid 13 ⟨7, 59131, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35233. -/
noncomputable def v35233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59131 group7_59131_valid 14 ⟨7, 59131, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35234. -/
noncomputable def v35234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59131 group7_59131_valid 15 ⟨7, 59131, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35235. -/
noncomputable def v35235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59131 group7_59131_valid 16 ⟨7, 59131, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35236. -/
noncomputable def v35236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59131 group7_59131_valid 17 ⟨7, 59131, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35237. -/
noncomputable def v35237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59131 group7_59131_valid 18 ⟨7, 59131, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35238. -/
noncomputable def v35238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59131 group7_59131_valid 19 ⟨7, 59131, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35239. -/
noncomputable def v35239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59131 group7_59131_valid 20 ⟨7, 59131, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35240. -/
noncomputable def v35240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59131 group7_59131_valid 21 ⟨7, 59131, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35241. -/
noncomputable def v35241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59131 group7_59131_valid 22 ⟨7, 59131, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35242. -/
noncomputable def v35242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59131 group7_59131_valid 23 ⟨7, 59131, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35243. -/
noncomputable def v35243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59131 group7_59131_valid 24 ⟨7, 59131, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35244. -/
noncomputable def v35244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59131 group7_59131_valid 25 ⟨7, 59131, 4, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35245. -/
noncomputable def v35245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59131 group7_59131_valid 26 ⟨7, 59131, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35246. -/
noncomputable def v35246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59131 group7_59131_valid 27 ⟨7, 59131, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35247. -/
noncomputable def v35247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59131 group7_59131_valid 28 ⟨7, 59131, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35248. -/
noncomputable def v35248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59131 group7_59131_valid 29 ⟨7, 59131, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35249. -/
noncomputable def v35249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59131 group7_59131_valid 30 ⟨7, 59131, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 59132. -/
noncomputable def group7Mask59132 : List PatternKey := [⟨7, 59132, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 59132, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59132, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132,
    2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 2, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 3, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59132, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 59132, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 59132, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59132, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132,
    4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 4, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 4, 14, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 6, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 59132, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 6, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 59132, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 59132, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59132, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132,
    9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 9, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 9, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 13, 14, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59132, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩]
theorem group7_59132_valid : ∀ k ∈ group7Mask59132, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (59132 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 35250. -/
noncomputable def v35250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 0 ⟨7, 59132, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35251. -/
noncomputable def v35251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 1 ⟨7, 59132, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35252. -/
noncomputable def v35252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 2 ⟨7, 59132, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35253. -/
noncomputable def v35253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 3 ⟨7, 59132, 2, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35254. -/
noncomputable def v35254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 4 ⟨7, 59132, 2, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35255. -/
noncomputable def v35255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 5 ⟨7, 59132, 2, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35256. -/
noncomputable def v35256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 6 ⟨7, 59132, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35257. -/
noncomputable def v35257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 7 ⟨7, 59132, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35258. -/
noncomputable def v35258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 8 ⟨7, 59132, 3, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35259. -/
noncomputable def v35259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 9 ⟨7, 59132, 3, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35260. -/
noncomputable def v35260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 10 ⟨7, 59132, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35261. -/
noncomputable def v35261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 11 ⟨7, 59132, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35262. -/
noncomputable def v35262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 12 ⟨7, 59132, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35263. -/
noncomputable def v35263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 13 ⟨7, 59132, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35264. -/
noncomputable def v35264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 14 ⟨7, 59132, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35265. -/
noncomputable def v35265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 15 ⟨7, 59132, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35266. -/
noncomputable def v35266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 16 ⟨7, 59132, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35267. -/
noncomputable def v35267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 17 ⟨7, 59132, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35268. -/
noncomputable def v35268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 18 ⟨7, 59132, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35269. -/
noncomputable def v35269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 19 ⟨7, 59132, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35270. -/
noncomputable def v35270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 20 ⟨7, 59132, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35271. -/
noncomputable def v35271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 21 ⟨7, 59132, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35272. -/
noncomputable def v35272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 22 ⟨7, 59132, 4, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35273. -/
noncomputable def v35273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 23 ⟨7, 59132, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35274. -/
noncomputable def v35274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 24 ⟨7, 59132, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35275. -/
noncomputable def v35275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 25 ⟨7, 59132, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35276. -/
noncomputable def v35276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 26 ⟨7, 59132, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35277. -/
noncomputable def v35277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 27 ⟨7, 59132, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35278. -/
noncomputable def v35278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 28 ⟨7, 59132, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35279. -/
noncomputable def v35279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 29 ⟨7, 59132, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35280. -/
noncomputable def v35280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 30 ⟨7, 59132, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35281. -/
noncomputable def v35281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 31 ⟨7, 59132, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35282. -/
noncomputable def v35282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 32 ⟨7, 59132, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35283. -/
noncomputable def v35283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 33 ⟨7, 59132, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35284. -/
noncomputable def v35284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 34 ⟨7, 59132, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35285. -/
noncomputable def v35285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 35 ⟨7, 59132, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35286. -/
noncomputable def v35286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 36 ⟨7, 59132, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35287. -/
noncomputable def v35287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 37 ⟨7, 59132, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35288. -/
noncomputable def v35288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 38 ⟨7, 59132, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35289. -/
noncomputable def v35289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 39 ⟨7, 59132, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35290. -/
noncomputable def v35290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 40 ⟨7, 59132, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35291. -/
noncomputable def v35291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59132 group7_59132_valid 41 ⟨7, 59132, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 59133. -/
noncomputable def group7Mask59133 : List PatternKey := [⟨7, 59133, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 59133, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59133, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133,
    0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 0, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 2, 2, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59133, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 59133, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 59133, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59133, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133,
    3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 3, 7, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 3, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59133, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 59133, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 4, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 59133, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59133, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133,
    4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 6, 6,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 6, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59133, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 59133, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 7, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 59133, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59133, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133,
    9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 9, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 13, 14, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 15, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩]
theorem group7_59133_valid : ∀ k ∈ group7Mask59133, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (59133 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 35292. -/
noncomputable def v35292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 0 ⟨7, 59133, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35293. -/
noncomputable def v35293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 1 ⟨7, 59133, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35294. -/
noncomputable def v35294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 2 ⟨7, 59133, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35295. -/
noncomputable def v35295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 3 ⟨7, 59133, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35296. -/
noncomputable def v35296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 4 ⟨7, 59133, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35297. -/
noncomputable def v35297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 5 ⟨7, 59133, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35298. -/
noncomputable def v35298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 6 ⟨7, 59133, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35299. -/
noncomputable def v35299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 7 ⟨7, 59133, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35300. -/
noncomputable def v35300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 8 ⟨7, 59133, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35301. -/
noncomputable def v35301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 9 ⟨7, 59133, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35302. -/
noncomputable def v35302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 10 ⟨7, 59133, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35303. -/
noncomputable def v35303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 11 ⟨7, 59133, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35304. -/
noncomputable def v35304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 12 ⟨7, 59133, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35305. -/
noncomputable def v35305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 13 ⟨7, 59133, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35306. -/
noncomputable def v35306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 14 ⟨7, 59133, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35307. -/
noncomputable def v35307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 15 ⟨7, 59133, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35308. -/
noncomputable def v35308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 16 ⟨7, 59133, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35309. -/
noncomputable def v35309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 17 ⟨7, 59133, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35310. -/
noncomputable def v35310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 18 ⟨7, 59133, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35311. -/
noncomputable def v35311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 19 ⟨7, 59133, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35312. -/
noncomputable def v35312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 20 ⟨7, 59133, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35313. -/
noncomputable def v35313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 21 ⟨7, 59133, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35314. -/
noncomputable def v35314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 22 ⟨7, 59133, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35315. -/
noncomputable def v35315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 23 ⟨7, 59133, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35316. -/
noncomputable def v35316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 24 ⟨7, 59133, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35317. -/
noncomputable def v35317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 25 ⟨7, 59133, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35318. -/
noncomputable def v35318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 26 ⟨7, 59133, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35319. -/
noncomputable def v35319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 27 ⟨7, 59133, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35320. -/
noncomputable def v35320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 28 ⟨7, 59133, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35321. -/
noncomputable def v35321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 29 ⟨7, 59133, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35322. -/
noncomputable def v35322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 30 ⟨7, 59133, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35323. -/
noncomputable def v35323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 31 ⟨7, 59133, 4, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35324. -/
noncomputable def v35324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 32 ⟨7, 59133, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35325. -/
noncomputable def v35325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 33 ⟨7, 59133, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35326. -/
noncomputable def v35326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 34 ⟨7, 59133, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35327. -/
noncomputable def v35327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 35 ⟨7, 59133, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35328. -/
noncomputable def v35328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 36 ⟨7, 59133, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35329. -/
noncomputable def v35329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 37 ⟨7, 59133, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35330. -/
noncomputable def v35330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 38 ⟨7, 59133, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35331. -/
noncomputable def v35331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 39 ⟨7, 59133, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35332. -/
noncomputable def v35332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 40 ⟨7, 59133, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35333. -/
noncomputable def v35333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 41 ⟨7, 59133, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35334. -/
noncomputable def v35334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 42 ⟨7, 59133, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35335. -/
noncomputable def v35335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 43 ⟨7, 59133, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35336. -/
noncomputable def v35336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 44 ⟨7, 59133, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35337. -/
noncomputable def v35337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 45 ⟨7, 59133, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35338. -/
noncomputable def v35338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 46 ⟨7, 59133, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35339. -/
noncomputable def v35339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 47 ⟨7, 59133, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35340. -/
noncomputable def v35340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 48 ⟨7, 59133, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35341. -/
noncomputable def v35341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 49 ⟨7, 59133, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35342. -/
noncomputable def v35342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59133 group7_59133_valid 50 ⟨7, 59133, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 59134. -/
noncomputable def group7Mask59134 : List PatternKey := [⟨7, 59134, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 59134, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59134, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134,
    1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 1, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 2, 2, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59134, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 59134, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 59134, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59134, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134,
    3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 3, 7, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 3, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59134, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 59134, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 4, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 59134, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59134, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134,
    4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 6, 6,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 6, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59134, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 59134, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 7, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 59134, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59134, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134,
    9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 9, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 13, 14, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 15, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩]
theorem group7_59134_valid : ∀ k ∈ group7Mask59134, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (59134 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 35343. -/
noncomputable def v35343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 0 ⟨7, 59134, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35344. -/
noncomputable def v35344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 1 ⟨7, 59134, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35345. -/
noncomputable def v35345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 2 ⟨7, 59134, 1, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35346. -/
noncomputable def v35346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 3 ⟨7, 59134, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35347. -/
noncomputable def v35347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 4 ⟨7, 59134, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35348. -/
noncomputable def v35348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 5 ⟨7, 59134, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35349. -/
noncomputable def v35349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 6 ⟨7, 59134, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35350. -/
noncomputable def v35350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 7 ⟨7, 59134, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35351. -/
noncomputable def v35351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 8 ⟨7, 59134, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35352. -/
noncomputable def v35352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 9 ⟨7, 59134, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35353. -/
noncomputable def v35353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 10 ⟨7, 59134, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35354. -/
noncomputable def v35354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 11 ⟨7, 59134, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35355. -/
noncomputable def v35355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 12 ⟨7, 59134, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35356. -/
noncomputable def v35356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 13 ⟨7, 59134, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35357. -/
noncomputable def v35357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 14 ⟨7, 59134, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35358. -/
noncomputable def v35358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 15 ⟨7, 59134, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35359. -/
noncomputable def v35359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 16 ⟨7, 59134, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35360. -/
noncomputable def v35360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 17 ⟨7, 59134, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35361. -/
noncomputable def v35361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 18 ⟨7, 59134, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35362. -/
noncomputable def v35362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 19 ⟨7, 59134, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35363. -/
noncomputable def v35363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 20 ⟨7, 59134, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35364. -/
noncomputable def v35364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 21 ⟨7, 59134, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35365. -/
noncomputable def v35365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 22 ⟨7, 59134, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35366. -/
noncomputable def v35366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 23 ⟨7, 59134, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35367. -/
noncomputable def v35367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 24 ⟨7, 59134, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35368. -/
noncomputable def v35368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 25 ⟨7, 59134, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35369. -/
noncomputable def v35369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 26 ⟨7, 59134, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35370. -/
noncomputable def v35370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 27 ⟨7, 59134, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35371. -/
noncomputable def v35371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 28 ⟨7, 59134, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35372. -/
noncomputable def v35372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 29 ⟨7, 59134, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35373. -/
noncomputable def v35373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 30 ⟨7, 59134, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35374. -/
noncomputable def v35374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 31 ⟨7, 59134, 4, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35375. -/
noncomputable def v35375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 32 ⟨7, 59134, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35376. -/
noncomputable def v35376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 33 ⟨7, 59134, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35377. -/
noncomputable def v35377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 34 ⟨7, 59134, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35378. -/
noncomputable def v35378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 35 ⟨7, 59134, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35379. -/
noncomputable def v35379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 36 ⟨7, 59134, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35380. -/
noncomputable def v35380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 37 ⟨7, 59134, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35381. -/
noncomputable def v35381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 38 ⟨7, 59134, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35382. -/
noncomputable def v35382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 39 ⟨7, 59134, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35383. -/
noncomputable def v35383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 40 ⟨7, 59134, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35384. -/
noncomputable def v35384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 41 ⟨7, 59134, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35385. -/
noncomputable def v35385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 42 ⟨7, 59134, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35386. -/
noncomputable def v35386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 43 ⟨7, 59134, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35387. -/
noncomputable def v35387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 44 ⟨7, 59134, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35388. -/
noncomputable def v35388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 45 ⟨7, 59134, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35389. -/
noncomputable def v35389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 46 ⟨7, 59134, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35390. -/
noncomputable def v35390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 47 ⟨7, 59134, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35391. -/
noncomputable def v35391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 48 ⟨7, 59134, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35392. -/
noncomputable def v35392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 49 ⟨7, 59134, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35393. -/
noncomputable def v35393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59134 group7_59134_valid 50 ⟨7, 59134, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 59135. -/
noncomputable def group7Mask59135 : List PatternKey := [⟨7, 59135, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 59135, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59135, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135,
    0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 0, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 0, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59135, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 59135, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 59135, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59135, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135,
    1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 2, 3,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 2, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59135, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 59135, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 2, 15, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 59135, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59135, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135,
    3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 3, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 4, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59135, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 59135, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 59135, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59135, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135,
    6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 6, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 7, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59135, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 7, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 59135, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 59135, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 59135, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59135, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59135, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_59135_valid : ∀ k ∈ group7Mask59135, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (59135 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 35394. -/
noncomputable def v35394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 0 ⟨7, 59135, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35395. -/
noncomputable def v35395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 1 ⟨7, 59135, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35396. -/
noncomputable def v35396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 2 ⟨7, 59135, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35397. -/
noncomputable def v35397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 3 ⟨7, 59135, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35398. -/
noncomputable def v35398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 4 ⟨7, 59135, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35399. -/
noncomputable def v35399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 5 ⟨7, 59135, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35400. -/
noncomputable def v35400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 6 ⟨7, 59135, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35401. -/
noncomputable def v35401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 7 ⟨7, 59135, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35402. -/
noncomputable def v35402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 8 ⟨7, 59135, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35403. -/
noncomputable def v35403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 9 ⟨7, 59135, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35404. -/
noncomputable def v35404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 10 ⟨7, 59135, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35405. -/
noncomputable def v35405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 11 ⟨7, 59135, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35406. -/
noncomputable def v35406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 12 ⟨7, 59135, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35407. -/
noncomputable def v35407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 13 ⟨7, 59135, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35408. -/
noncomputable def v35408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 14 ⟨7, 59135, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35409. -/
noncomputable def v35409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 15 ⟨7, 59135, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35410. -/
noncomputable def v35410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 16 ⟨7, 59135, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35411. -/
noncomputable def v35411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 17 ⟨7, 59135, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35412. -/
noncomputable def v35412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 18 ⟨7, 59135, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35413. -/
noncomputable def v35413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 19 ⟨7, 59135, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35414. -/
noncomputable def v35414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 20 ⟨7, 59135, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35415. -/
noncomputable def v35415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 21 ⟨7, 59135, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35416. -/
noncomputable def v35416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 22 ⟨7, 59135, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35417. -/
noncomputable def v35417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 23 ⟨7, 59135, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35418. -/
noncomputable def v35418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 24 ⟨7, 59135, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35419. -/
noncomputable def v35419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 25 ⟨7, 59135, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35420. -/
noncomputable def v35420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 26 ⟨7, 59135, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35421. -/
noncomputable def v35421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 27 ⟨7, 59135, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35422. -/
noncomputable def v35422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 28 ⟨7, 59135, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35423. -/
noncomputable def v35423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 29 ⟨7, 59135, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35424. -/
noncomputable def v35424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 30 ⟨7, 59135, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35425. -/
noncomputable def v35425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 31 ⟨7, 59135, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35426. -/
noncomputable def v35426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 32 ⟨7, 59135, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35427. -/
noncomputable def v35427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 33 ⟨7, 59135, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35428. -/
noncomputable def v35428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 34 ⟨7, 59135, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35429. -/
noncomputable def v35429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 35 ⟨7, 59135, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35430. -/
noncomputable def v35430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 36 ⟨7, 59135, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35431. -/
noncomputable def v35431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 37 ⟨7, 59135, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35432. -/
noncomputable def v35432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 38 ⟨7, 59135, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35433. -/
noncomputable def v35433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 39 ⟨7, 59135, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35434. -/
noncomputable def v35434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 40 ⟨7, 59135, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35435. -/
noncomputable def v35435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 41 ⟨7, 59135, 4, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35436. -/
noncomputable def v35436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 42 ⟨7, 59135, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35437. -/
noncomputable def v35437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 43 ⟨7, 59135, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35438. -/
noncomputable def v35438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 44 ⟨7, 59135, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35439. -/
noncomputable def v35439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 45 ⟨7, 59135, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35440. -/
noncomputable def v35440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 46 ⟨7, 59135, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35441. -/
noncomputable def v35441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 47 ⟨7, 59135, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35442. -/
noncomputable def v35442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 48 ⟨7, 59135, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35443. -/
noncomputable def v35443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 49 ⟨7, 59135, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35444. -/
noncomputable def v35444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 50 ⟨7, 59135, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35445. -/
noncomputable def v35445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 51 ⟨7, 59135, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35446. -/
noncomputable def v35446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 52 ⟨7, 59135, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35447. -/
noncomputable def v35447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 53 ⟨7, 59135, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35448. -/
noncomputable def v35448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 54 ⟨7, 59135, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35449. -/
noncomputable def v35449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 55 ⟨7, 59135, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35450. -/
noncomputable def v35450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 56 ⟨7, 59135, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35451. -/
noncomputable def v35451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 57 ⟨7, 59135, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35452. -/
noncomputable def v35452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 58 ⟨7, 59135, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35453. -/
noncomputable def v35453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 59 ⟨7, 59135, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35454. -/
noncomputable def v35454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59135 group7_59135_valid 60 ⟨7, 59135, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 59324. -/
noncomputable def group7Mask59324 : List PatternKey := [⟨7, 59324, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 59324, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59324, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59324, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59324, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59324,
    2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59324, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59324, 2, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59324, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59324, 4, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59324, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59324, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 59324, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59324, 4, 14, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 59324, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59324, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 59324, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59324, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59324, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_59324_valid : ∀ k ∈ group7Mask59324, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (59324 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 35455. -/
noncomputable def v35455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59324 group7_59324_valid 0 ⟨7, 59324, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35456. -/
noncomputable def v35456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59324 group7_59324_valid 1 ⟨7, 59324, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35457. -/
noncomputable def v35457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59324 group7_59324_valid 2 ⟨7, 59324, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35458. -/
noncomputable def v35458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59324 group7_59324_valid 3 ⟨7, 59324, 2, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35459. -/
noncomputable def v35459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59324 group7_59324_valid 4 ⟨7, 59324, 2, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35460. -/
noncomputable def v35460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59324 group7_59324_valid 5 ⟨7, 59324, 2, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35461. -/
noncomputable def v35461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59324 group7_59324_valid 6 ⟨7, 59324, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35462. -/
noncomputable def v35462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59324 group7_59324_valid 7 ⟨7, 59324, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35463. -/
noncomputable def v35463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59324 group7_59324_valid 8 ⟨7, 59324, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35464. -/
noncomputable def v35464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59324 group7_59324_valid 9 ⟨7, 59324, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35465. -/
noncomputable def v35465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59324 group7_59324_valid 10 ⟨7, 59324, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35466. -/
noncomputable def v35466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59324 group7_59324_valid 11 ⟨7, 59324, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35467. -/
noncomputable def v35467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59324 group7_59324_valid 12 ⟨7, 59324, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35468. -/
noncomputable def v35468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59324 group7_59324_valid 13 ⟨7, 59324, 4, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35469. -/
noncomputable def v35469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59324 group7_59324_valid 14 ⟨7, 59324, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35470. -/
noncomputable def v35470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59324 group7_59324_valid 15 ⟨7, 59324, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35471. -/
noncomputable def v35471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59324 group7_59324_valid 16 ⟨7, 59324, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35472. -/
noncomputable def v35472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59324 group7_59324_valid 17 ⟨7, 59324, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35473. -/
noncomputable def v35473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59324 group7_59324_valid 18 ⟨7, 59324, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 59325. -/
noncomputable def group7Mask59325 : List PatternKey := [⟨7, 59325, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 59325, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59325, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59325, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59325, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59325,
    2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59325, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59325, 2, 4, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59325, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59325, 2, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 59325, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59325, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 59325, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59325, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 59325, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59325, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59325, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59325, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59325,
    4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59325, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59325, 13,
    13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59325, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59325, 13, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59325, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_59325_valid : ∀ k ∈ group7Mask59325, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (59325 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 35474. -/
noncomputable def v35474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59325 group7_59325_valid 0 ⟨7, 59325, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35475. -/
noncomputable def v35475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59325 group7_59325_valid 1 ⟨7, 59325, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35476. -/
noncomputable def v35476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59325 group7_59325_valid 2 ⟨7, 59325, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35477. -/
noncomputable def v35477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59325 group7_59325_valid 3 ⟨7, 59325, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35478. -/
noncomputable def v35478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59325 group7_59325_valid 4 ⟨7, 59325, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35479. -/
noncomputable def v35479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59325 group7_59325_valid 5 ⟨7, 59325, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35480. -/
noncomputable def v35480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59325 group7_59325_valid 6 ⟨7, 59325, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35481. -/
noncomputable def v35481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59325 group7_59325_valid 7 ⟨7, 59325, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35482. -/
noncomputable def v35482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59325 group7_59325_valid 8 ⟨7, 59325, 2, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35483. -/
noncomputable def v35483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59325 group7_59325_valid 9 ⟨7, 59325, 2, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35484. -/
noncomputable def v35484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59325 group7_59325_valid 10 ⟨7, 59325, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35485. -/
noncomputable def v35485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59325 group7_59325_valid 11 ⟨7, 59325, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35486. -/
noncomputable def v35486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59325 group7_59325_valid 12 ⟨7, 59325, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35487. -/
noncomputable def v35487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59325 group7_59325_valid 13 ⟨7, 59325, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35488. -/
noncomputable def v35488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59325 group7_59325_valid 14 ⟨7, 59325, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35489. -/
noncomputable def v35489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59325 group7_59325_valid 15 ⟨7, 59325, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35490. -/
noncomputable def v35490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59325 group7_59325_valid 16 ⟨7, 59325, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35491. -/
noncomputable def v35491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59325 group7_59325_valid 17 ⟨7, 59325, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35492. -/
noncomputable def v35492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59325 group7_59325_valid 18 ⟨7, 59325, 4, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35493. -/
noncomputable def v35493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59325 group7_59325_valid 19 ⟨7, 59325, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35494. -/
noncomputable def v35494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59325 group7_59325_valid 20 ⟨7, 59325, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35495. -/
noncomputable def v35495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59325 group7_59325_valid 21 ⟨7, 59325, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35496. -/
noncomputable def v35496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59325 group7_59325_valid 22 ⟨7, 59325, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35497. -/
noncomputable def v35497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59325 group7_59325_valid 23 ⟨7, 59325, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 59326. -/
noncomputable def group7Mask59326 : List PatternKey := [⟨7, 59326, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 59326, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59326, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326,
    1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 2, 2,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 2, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59326, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 59326, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 59326, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59326, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326,
    4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 4, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 4, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 7, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 59326, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 7, 13, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 59326, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59326, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326,
    9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 13,
    13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 13, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_59326_valid : ∀ k ∈ group7Mask59326, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (59326 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 35498. -/
noncomputable def v35498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 0 ⟨7, 59326, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35499. -/
noncomputable def v35499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 1 ⟨7, 59326, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35500. -/
noncomputable def v35500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 2 ⟨7, 59326, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35501. -/
noncomputable def v35501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 3 ⟨7, 59326, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35502. -/
noncomputable def v35502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 4 ⟨7, 59326, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35503. -/
noncomputable def v35503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 5 ⟨7, 59326, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35504. -/
noncomputable def v35504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 6 ⟨7, 59326, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35505. -/
noncomputable def v35505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 7 ⟨7, 59326, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35506. -/
noncomputable def v35506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 8 ⟨7, 59326, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35507. -/
noncomputable def v35507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 9 ⟨7, 59326, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35508. -/
noncomputable def v35508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 10 ⟨7, 59326, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35509. -/
noncomputable def v35509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 11 ⟨7, 59326, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35510. -/
noncomputable def v35510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 12 ⟨7, 59326, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35511. -/
noncomputable def v35511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 13 ⟨7, 59326, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35512. -/
noncomputable def v35512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 14 ⟨7, 59326, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35513. -/
noncomputable def v35513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 15 ⟨7, 59326, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35514. -/
noncomputable def v35514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 16 ⟨7, 59326, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35515. -/
noncomputable def v35515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 17 ⟨7, 59326, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35516. -/
noncomputable def v35516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 18 ⟨7, 59326, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35517. -/
noncomputable def v35517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 19 ⟨7, 59326, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35518. -/
noncomputable def v35518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 20 ⟨7, 59326, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35519. -/
noncomputable def v35519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 21 ⟨7, 59326, 4, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35520. -/
noncomputable def v35520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 22 ⟨7, 59326, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35521. -/
noncomputable def v35521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 23 ⟨7, 59326, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35522. -/
noncomputable def v35522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 24 ⟨7, 59326, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35523. -/
noncomputable def v35523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 25 ⟨7, 59326, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35524. -/
noncomputable def v35524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 26 ⟨7, 59326, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35525. -/
noncomputable def v35525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 27 ⟨7, 59326, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35526. -/
noncomputable def v35526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 28 ⟨7, 59326, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35527. -/
noncomputable def v35527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 29 ⟨7, 59326, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35528. -/
noncomputable def v35528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 30 ⟨7, 59326, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35529. -/
noncomputable def v35529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 31 ⟨7, 59326, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35530. -/
noncomputable def v35530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 32 ⟨7, 59326, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35531. -/
noncomputable def v35531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 33 ⟨7, 59326, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35532. -/
noncomputable def v35532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 34 ⟨7, 59326, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35533. -/
noncomputable def v35533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 35 ⟨7, 59326, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35534. -/
noncomputable def v35534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59326 group7_59326_valid 36 ⟨7, 59326, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 59327. -/
noncomputable def group7Mask59327 : List PatternKey := [⟨7, 59327, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 59327, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59327, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327,
    0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 0, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 1, 2, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59327, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 59327, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 59327, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59327, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327,
    2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 2, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 2, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59327, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 59327, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 59327, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59327, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327,
    7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 7, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 7, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59327, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 59327, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 9, 14, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 59327, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 59327, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59327, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_59327_valid : ∀ k ∈ group7Mask59327, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (59327 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 35535. -/
noncomputable def v35535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 0 ⟨7, 59327, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35536. -/
noncomputable def v35536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 1 ⟨7, 59327, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35537. -/
noncomputable def v35537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 2 ⟨7, 59327, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35538. -/
noncomputable def v35538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 3 ⟨7, 59327, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35539. -/
noncomputable def v35539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 4 ⟨7, 59327, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35540. -/
noncomputable def v35540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 5 ⟨7, 59327, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35541. -/
noncomputable def v35541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 6 ⟨7, 59327, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35542. -/
noncomputable def v35542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 7 ⟨7, 59327, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35543. -/
noncomputable def v35543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 8 ⟨7, 59327, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35544. -/
noncomputable def v35544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 9 ⟨7, 59327, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35545. -/
noncomputable def v35545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 10 ⟨7, 59327, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35546. -/
noncomputable def v35546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 11 ⟨7, 59327, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35547. -/
noncomputable def v35547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 12 ⟨7, 59327, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35548. -/
noncomputable def v35548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 13 ⟨7, 59327, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35549. -/
noncomputable def v35549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 14 ⟨7, 59327, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35550. -/
noncomputable def v35550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 15 ⟨7, 59327, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35551. -/
noncomputable def v35551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 16 ⟨7, 59327, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35552. -/
noncomputable def v35552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 17 ⟨7, 59327, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35553. -/
noncomputable def v35553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 18 ⟨7, 59327, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35554. -/
noncomputable def v35554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 19 ⟨7, 59327, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35555. -/
noncomputable def v35555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 20 ⟨7, 59327, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35556. -/
noncomputable def v35556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 21 ⟨7, 59327, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35557. -/
noncomputable def v35557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 22 ⟨7, 59327, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35558. -/
noncomputable def v35558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 23 ⟨7, 59327, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35559. -/
noncomputable def v35559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 24 ⟨7, 59327, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35560. -/
noncomputable def v35560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 25 ⟨7, 59327, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35561. -/
noncomputable def v35561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 26 ⟨7, 59327, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35562. -/
noncomputable def v35562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 27 ⟨7, 59327, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35563. -/
noncomputable def v35563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 28 ⟨7, 59327, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35564. -/
noncomputable def v35564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 29 ⟨7, 59327, 4, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35565. -/
noncomputable def v35565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 30 ⟨7, 59327, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35566. -/
noncomputable def v35566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 31 ⟨7, 59327, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35567. -/
noncomputable def v35567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 32 ⟨7, 59327, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35568. -/
noncomputable def v35568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 33 ⟨7, 59327, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35569. -/
noncomputable def v35569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 34 ⟨7, 59327, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35570. -/
noncomputable def v35570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 35 ⟨7, 59327, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35571. -/
noncomputable def v35571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 36 ⟨7, 59327, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35572. -/
noncomputable def v35572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 37 ⟨7, 59327, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35573. -/
noncomputable def v35573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 38 ⟨7, 59327, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35574. -/
noncomputable def v35574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 39 ⟨7, 59327, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35575. -/
noncomputable def v35575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 40 ⟨7, 59327, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35576. -/
noncomputable def v35576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 41 ⟨7, 59327, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35577. -/
noncomputable def v35577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 42 ⟨7, 59327, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35578. -/
noncomputable def v35578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 43 ⟨7, 59327, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35579. -/
noncomputable def v35579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59327 group7_59327_valid 44 ⟨7, 59327, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 59390. -/
noncomputable def group7Mask59390 : List PatternKey := [⟨7, 59390, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 59390, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59390, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390,
    1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 1, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 2, 3, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59390, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 59390, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 59390, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59390, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390,
    4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 4, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 4, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 13, 14, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59390, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩]
theorem group7_59390_valid : ∀ k ∈ group7Mask59390, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (59390 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 35580. -/
noncomputable def v35580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59390 group7_59390_valid 0 ⟨7, 59390, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35581. -/
noncomputable def v35581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59390 group7_59390_valid 1 ⟨7, 59390, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35582. -/
noncomputable def v35582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59390 group7_59390_valid 2 ⟨7, 59390, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35583. -/
noncomputable def v35583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59390 group7_59390_valid 3 ⟨7, 59390, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35584. -/
noncomputable def v35584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59390 group7_59390_valid 4 ⟨7, 59390, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35585. -/
noncomputable def v35585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59390 group7_59390_valid 5 ⟨7, 59390, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35586. -/
noncomputable def v35586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59390 group7_59390_valid 6 ⟨7, 59390, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35587. -/
noncomputable def v35587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59390 group7_59390_valid 7 ⟨7, 59390, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35588. -/
noncomputable def v35588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59390 group7_59390_valid 8 ⟨7, 59390, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35589. -/
noncomputable def v35589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59390 group7_59390_valid 9 ⟨7, 59390, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35590. -/
noncomputable def v35590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59390 group7_59390_valid 10 ⟨7, 59390, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35591. -/
noncomputable def v35591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59390 group7_59390_valid 11 ⟨7, 59390, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35592. -/
noncomputable def v35592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59390 group7_59390_valid 12 ⟨7, 59390, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35593. -/
noncomputable def v35593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59390 group7_59390_valid 13 ⟨7, 59390, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35594. -/
noncomputable def v35594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59390 group7_59390_valid 14 ⟨7, 59390, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35595. -/
noncomputable def v35595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59390 group7_59390_valid 15 ⟨7, 59390, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35596. -/
noncomputable def v35596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59390 group7_59390_valid 16 ⟨7, 59390, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35597. -/
noncomputable def v35597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59390 group7_59390_valid 17 ⟨7, 59390, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35598. -/
noncomputable def v35598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59390 group7_59390_valid 18 ⟨7, 59390, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35599. -/
noncomputable def v35599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59390 group7_59390_valid 19 ⟨7, 59390, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35600. -/
noncomputable def v35600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59390 group7_59390_valid 20 ⟨7, 59390, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35601. -/
noncomputable def v35601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59390 group7_59390_valid 21 ⟨7, 59390, 4, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35602. -/
noncomputable def v35602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59390 group7_59390_valid 22 ⟨7, 59390, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35603. -/
noncomputable def v35603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59390 group7_59390_valid 23 ⟨7, 59390, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35604. -/
noncomputable def v35604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59390 group7_59390_valid 24 ⟨7, 59390, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35605. -/
noncomputable def v35605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59390 group7_59390_valid 25 ⟨7, 59390, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35606. -/
noncomputable def v35606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59390 group7_59390_valid 26 ⟨7, 59390, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 59391. -/
noncomputable def group7Mask59391 : List PatternKey := [⟨7, 59391, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 59391, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59391, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391,
    0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 1, 2,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 1, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59391, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 59391, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 1, 15, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 59391, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59391, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391,
    2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 2, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 4, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59391, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 59391, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 4, 13, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 59391, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59391, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59391, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_59391_valid : ∀ k ∈ group7Mask59391, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (59391 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 35607. -/
noncomputable def v35607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 0 ⟨7, 59391, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35608. -/
noncomputable def v35608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 1 ⟨7, 59391, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35609. -/
noncomputable def v35609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 2 ⟨7, 59391, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35610. -/
noncomputable def v35610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 3 ⟨7, 59391, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35611. -/
noncomputable def v35611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 4 ⟨7, 59391, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35612. -/
noncomputable def v35612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 5 ⟨7, 59391, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35613. -/
noncomputable def v35613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 6 ⟨7, 59391, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35614. -/
noncomputable def v35614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 7 ⟨7, 59391, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35615. -/
noncomputable def v35615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 8 ⟨7, 59391, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35616. -/
noncomputable def v35616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 9 ⟨7, 59391, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35617. -/
noncomputable def v35617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 10 ⟨7, 59391, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35618. -/
noncomputable def v35618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 11 ⟨7, 59391, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35619. -/
noncomputable def v35619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 12 ⟨7, 59391, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35620. -/
noncomputable def v35620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 13 ⟨7, 59391, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35621. -/
noncomputable def v35621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 14 ⟨7, 59391, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35622. -/
noncomputable def v35622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 15 ⟨7, 59391, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35623. -/
noncomputable def v35623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 16 ⟨7, 59391, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35624. -/
noncomputable def v35624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 17 ⟨7, 59391, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35625. -/
noncomputable def v35625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 18 ⟨7, 59391, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35626. -/
noncomputable def v35626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 19 ⟨7, 59391, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35627. -/
noncomputable def v35627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 20 ⟨7, 59391, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35628. -/
noncomputable def v35628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 21 ⟨7, 59391, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35629. -/
noncomputable def v35629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 22 ⟨7, 59391, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35630. -/
noncomputable def v35630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 23 ⟨7, 59391, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35631. -/
noncomputable def v35631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 24 ⟨7, 59391, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35632. -/
noncomputable def v35632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 25 ⟨7, 59391, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35633. -/
noncomputable def v35633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 26 ⟨7, 59391, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35634. -/
noncomputable def v35634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 27 ⟨7, 59391, 4, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35635. -/
noncomputable def v35635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 28 ⟨7, 59391, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35636. -/
noncomputable def v35636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 29 ⟨7, 59391, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35637. -/
noncomputable def v35637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 30 ⟨7, 59391, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35638. -/
noncomputable def v35638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 31 ⟨7, 59391, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35639. -/
noncomputable def v35639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59391 group7_59391_valid 32 ⟨7, 59391, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 61111. -/
noncomputable def group7Mask61111 : List PatternKey := [⟨7, 61111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61111, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111,
    0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 0, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 2, 2, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61111, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 61111, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 61111, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61111, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111,
    4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 7, 7,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 7, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61111, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 7, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 61111, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 9, 10, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 61111, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_61111_valid : ∀ k ∈ group7Mask61111, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (61111 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 35640. -/
noncomputable def v35640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61111 group7_61111_valid 0 ⟨7, 61111, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35641. -/
noncomputable def v35641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61111 group7_61111_valid 1 ⟨7, 61111, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35642. -/
noncomputable def v35642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61111 group7_61111_valid 2 ⟨7, 61111, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35643. -/
noncomputable def v35643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61111 group7_61111_valid 3 ⟨7, 61111, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35644. -/
noncomputable def v35644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61111 group7_61111_valid 4 ⟨7, 61111, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35645. -/
noncomputable def v35645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61111 group7_61111_valid 5 ⟨7, 61111, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35646. -/
noncomputable def v35646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61111 group7_61111_valid 6 ⟨7, 61111, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35647. -/
noncomputable def v35647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61111 group7_61111_valid 7 ⟨7, 61111, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35648. -/
noncomputable def v35648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61111 group7_61111_valid 8 ⟨7, 61111, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35649. -/
noncomputable def v35649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61111 group7_61111_valid 9 ⟨7, 61111, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35650. -/
noncomputable def v35650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61111 group7_61111_valid 10 ⟨7, 61111, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35651. -/
noncomputable def v35651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61111 group7_61111_valid 11 ⟨7, 61111, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35652. -/
noncomputable def v35652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61111 group7_61111_valid 12 ⟨7, 61111, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35653. -/
noncomputable def v35653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61111 group7_61111_valid 13 ⟨7, 61111, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35654. -/
noncomputable def v35654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61111 group7_61111_valid 14 ⟨7, 61111, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35655. -/
noncomputable def v35655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61111 group7_61111_valid 15 ⟨7, 61111, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35656. -/
noncomputable def v35656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61111 group7_61111_valid 16 ⟨7, 61111, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35657. -/
noncomputable def v35657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61111 group7_61111_valid 17 ⟨7, 61111, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35658. -/
noncomputable def v35658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61111 group7_61111_valid 18 ⟨7, 61111, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35659. -/
noncomputable def v35659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61111 group7_61111_valid 19 ⟨7, 61111, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35660. -/
noncomputable def v35660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61111 group7_61111_valid 20 ⟨7, 61111, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35661. -/
noncomputable def v35661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61111 group7_61111_valid 21 ⟨7, 61111, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35662. -/
noncomputable def v35662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61111 group7_61111_valid 22 ⟨7, 61111, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35663. -/
noncomputable def v35663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61111 group7_61111_valid 23 ⟨7, 61111, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35664. -/
noncomputable def v35664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61111 group7_61111_valid 24 ⟨7, 61111, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35665. -/
noncomputable def v35665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61111 group7_61111_valid 25 ⟨7, 61111, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35666. -/
noncomputable def v35666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61111 group7_61111_valid 26 ⟨7, 61111, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35667. -/
noncomputable def v35667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61111 group7_61111_valid 27 ⟨7, 61111, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35668. -/
noncomputable def v35668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61111 group7_61111_valid 28 ⟨7, 61111, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35669. -/
noncomputable def v35669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61111 group7_61111_valid 29 ⟨7, 61111, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35670. -/
noncomputable def v35670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61111 group7_61111_valid 30 ⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 61112. -/
noncomputable def group7Mask61112 : List PatternKey := [⟨7, 61112, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61112, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61112, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61112, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61112, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61112,
    4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61112, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61112, 4, 7, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61112, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61112, 4, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61112, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61112, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 61112, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_61112_valid : ∀ k ∈ group7Mask61112, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (61112 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 35671. -/
noncomputable def v35671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61112 group7_61112_valid 0 ⟨7, 61112, 3, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35672. -/
noncomputable def v35672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61112 group7_61112_valid 1 ⟨7, 61112, 3, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35673. -/
noncomputable def v35673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61112 group7_61112_valid 2 ⟨7, 61112, 3, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35674. -/
noncomputable def v35674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61112 group7_61112_valid 3 ⟨7, 61112, 3, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35675. -/
noncomputable def v35675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61112 group7_61112_valid 4 ⟨7, 61112, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35676. -/
noncomputable def v35676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61112 group7_61112_valid 5 ⟨7, 61112, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35677. -/
noncomputable def v35677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61112 group7_61112_valid 6 ⟨7, 61112, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35678. -/
noncomputable def v35678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61112 group7_61112_valid 7 ⟨7, 61112, 4, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35679. -/
noncomputable def v35679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61112 group7_61112_valid 8 ⟨7, 61112, 4, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35680. -/
noncomputable def v35680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61112 group7_61112_valid 9 ⟨7, 61112, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35681. -/
noncomputable def v35681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61112 group7_61112_valid 10 ⟨7, 61112, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35682. -/
noncomputable def v35682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61112 group7_61112_valid 11 ⟨7, 61112, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35683. -/
noncomputable def v35683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61112 group7_61112_valid 12 ⟨7, 61112, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 61113. -/
noncomputable def group7Mask61113 : List PatternKey := [⟨7, 61113, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61113, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61113, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113,
    0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 0, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 3, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61113, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 61113, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 3, 13, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 61113, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61113, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113,
    4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 4, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 4, 14, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 7, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 61113, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 61113, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 7, 15, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 61113, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61113, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113,
    9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 11,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 11, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 13, 14, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 15, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩]
theorem group7_61113_valid : ∀ k ∈ group7Mask61113, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (61113 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 35684. -/
noncomputable def v35684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 0 ⟨7, 61113, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35685. -/
noncomputable def v35685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 1 ⟨7, 61113, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35686. -/
noncomputable def v35686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 2 ⟨7, 61113, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35687. -/
noncomputable def v35687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 3 ⟨7, 61113, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35688. -/
noncomputable def v35688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 4 ⟨7, 61113, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35689. -/
noncomputable def v35689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 5 ⟨7, 61113, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35690. -/
noncomputable def v35690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 6 ⟨7, 61113, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35691. -/
noncomputable def v35691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 7 ⟨7, 61113, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35692. -/
noncomputable def v35692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 8 ⟨7, 61113, 3, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35693. -/
noncomputable def v35693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 9 ⟨7, 61113, 3, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35694. -/
noncomputable def v35694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 10 ⟨7, 61113, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35695. -/
noncomputable def v35695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 11 ⟨7, 61113, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35696. -/
noncomputable def v35696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 12 ⟨7, 61113, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35697. -/
noncomputable def v35697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 13 ⟨7, 61113, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35698. -/
noncomputable def v35698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 14 ⟨7, 61113, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35699. -/
noncomputable def v35699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 15 ⟨7, 61113, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35700. -/
noncomputable def v35700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 16 ⟨7, 61113, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35701. -/
noncomputable def v35701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 17 ⟨7, 61113, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35702. -/
noncomputable def v35702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 18 ⟨7, 61113, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35703. -/
noncomputable def v35703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 19 ⟨7, 61113, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35704. -/
noncomputable def v35704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 20 ⟨7, 61113, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35705. -/
noncomputable def v35705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 21 ⟨7, 61113, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35706. -/
noncomputable def v35706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 22 ⟨7, 61113, 4, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35707. -/
noncomputable def v35707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 23 ⟨7, 61113, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35708. -/
noncomputable def v35708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 24 ⟨7, 61113, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35709. -/
noncomputable def v35709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 25 ⟨7, 61113, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35710. -/
noncomputable def v35710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 26 ⟨7, 61113, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35711. -/
noncomputable def v35711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 27 ⟨7, 61113, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35712. -/
noncomputable def v35712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 28 ⟨7, 61113, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35713. -/
noncomputable def v35713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 29 ⟨7, 61113, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35714. -/
noncomputable def v35714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 30 ⟨7, 61113, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35715. -/
noncomputable def v35715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 31 ⟨7, 61113, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35716. -/
noncomputable def v35716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 32 ⟨7, 61113, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35717. -/
noncomputable def v35717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 33 ⟨7, 61113, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35718. -/
noncomputable def v35718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 34 ⟨7, 61113, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35719. -/
noncomputable def v35719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 35 ⟨7, 61113, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35720. -/
noncomputable def v35720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 36 ⟨7, 61113, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35721. -/
noncomputable def v35721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 37 ⟨7, 61113, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35722. -/
noncomputable def v35722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 38 ⟨7, 61113, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35723. -/
noncomputable def v35723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 39 ⟨7, 61113, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35724. -/
noncomputable def v35724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 40 ⟨7, 61113, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35725. -/
noncomputable def v35725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61113 group7_61113_valid 41 ⟨7, 61113, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 61115. -/
noncomputable def group7Mask61115 : List PatternKey := [⟨7, 61115, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61115, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61115, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115,
    0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 0, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 3, 3, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61115, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 61115, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 61115, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61115, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115,
    4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 7, 7,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 7, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61115, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 7, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 61115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 9, 10, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 61115, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61115, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_61115_valid : ∀ k ∈ group7Mask61115, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (61115 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 35726. -/
noncomputable def v35726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61115 group7_61115_valid 0 ⟨7, 61115, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35727. -/
noncomputable def v35727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61115 group7_61115_valid 1 ⟨7, 61115, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35728. -/
noncomputable def v35728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61115 group7_61115_valid 2 ⟨7, 61115, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35729. -/
noncomputable def v35729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61115 group7_61115_valid 3 ⟨7, 61115, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35730. -/
noncomputable def v35730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61115 group7_61115_valid 4 ⟨7, 61115, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35731. -/
noncomputable def v35731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61115 group7_61115_valid 5 ⟨7, 61115, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35732. -/
noncomputable def v35732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61115 group7_61115_valid 6 ⟨7, 61115, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35733. -/
noncomputable def v35733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61115 group7_61115_valid 7 ⟨7, 61115, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35734. -/
noncomputable def v35734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61115 group7_61115_valid 8 ⟨7, 61115, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35735. -/
noncomputable def v35735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61115 group7_61115_valid 9 ⟨7, 61115, 3, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35736. -/
noncomputable def v35736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61115 group7_61115_valid 10 ⟨7, 61115, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35737. -/
noncomputable def v35737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61115 group7_61115_valid 11 ⟨7, 61115, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35738. -/
noncomputable def v35738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61115 group7_61115_valid 12 ⟨7, 61115, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35739. -/
noncomputable def v35739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61115 group7_61115_valid 13 ⟨7, 61115, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35740. -/
noncomputable def v35740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61115 group7_61115_valid 14 ⟨7, 61115, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35741. -/
noncomputable def v35741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61115 group7_61115_valid 15 ⟨7, 61115, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35742. -/
noncomputable def v35742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61115 group7_61115_valid 16 ⟨7, 61115, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35743. -/
noncomputable def v35743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61115 group7_61115_valid 17 ⟨7, 61115, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35744. -/
noncomputable def v35744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61115 group7_61115_valid 18 ⟨7, 61115, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35745. -/
noncomputable def v35745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61115 group7_61115_valid 19 ⟨7, 61115, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35746. -/
noncomputable def v35746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61115 group7_61115_valid 20 ⟨7, 61115, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35747. -/
noncomputable def v35747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61115 group7_61115_valid 21 ⟨7, 61115, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35748. -/
noncomputable def v35748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61115 group7_61115_valid 22 ⟨7, 61115, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35749. -/
noncomputable def v35749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61115 group7_61115_valid 23 ⟨7, 61115, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35750. -/
noncomputable def v35750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61115 group7_61115_valid 24 ⟨7, 61115, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35751. -/
noncomputable def v35751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61115 group7_61115_valid 25 ⟨7, 61115, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35752. -/
noncomputable def v35752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61115 group7_61115_valid 26 ⟨7, 61115, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35753. -/
noncomputable def v35753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61115 group7_61115_valid 27 ⟨7, 61115, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35754. -/
noncomputable def v35754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61115 group7_61115_valid 28 ⟨7, 61115, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35755. -/
noncomputable def v35755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61115 group7_61115_valid 29 ⟨7, 61115, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35756. -/
noncomputable def v35756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61115 group7_61115_valid 30 ⟨7, 61115, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 61116. -/
noncomputable def group7Mask61116 : List PatternKey := [⟨7, 61116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 61116, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61116, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61116, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61116, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61116,
    3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61116, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61116, 3, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61116, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61116, 4, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 61116, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61116, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 61116, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61116, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 61116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61116, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    61116, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_61116_valid : ∀ k ∈ group7Mask61116, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (61116 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 35757. -/
noncomputable def v35757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61116 group7_61116_valid 0 ⟨7, 61116, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35758. -/
noncomputable def v35758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61116 group7_61116_valid 1 ⟨7, 61116, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35759. -/
noncomputable def v35759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61116 group7_61116_valid 2 ⟨7, 61116, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35760. -/
noncomputable def v35760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61116 group7_61116_valid 3 ⟨7, 61116, 2, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35761. -/
noncomputable def v35761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61116 group7_61116_valid 4 ⟨7, 61116, 3, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35762. -/
noncomputable def v35762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61116 group7_61116_valid 5 ⟨7, 61116, 3, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35763. -/
noncomputable def v35763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61116 group7_61116_valid 6 ⟨7, 61116, 3, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35764. -/
noncomputable def v35764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61116 group7_61116_valid 7 ⟨7, 61116, 3, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35765. -/
noncomputable def v35765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61116 group7_61116_valid 8 ⟨7, 61116, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35766. -/
noncomputable def v35766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61116 group7_61116_valid 9 ⟨7, 61116, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35767. -/
noncomputable def v35767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61116 group7_61116_valid 10 ⟨7, 61116, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35768. -/
noncomputable def v35768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61116 group7_61116_valid 11 ⟨7, 61116, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35769. -/
noncomputable def v35769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61116 group7_61116_valid 12 ⟨7, 61116, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35770. -/
noncomputable def v35770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61116 group7_61116_valid 13 ⟨7, 61116, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35771. -/
noncomputable def v35771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61116 group7_61116_valid 14 ⟨7, 61116, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35772. -/
noncomputable def v35772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61116 group7_61116_valid 15 ⟨7, 61116, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35773. -/
noncomputable def v35773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask61116 group7_61116_valid 16 ⟨7, 61116, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
end EN.Certificate.SharedKeys
