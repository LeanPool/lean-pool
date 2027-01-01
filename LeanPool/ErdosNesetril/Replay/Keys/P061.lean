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
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0111981

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The canonical keys on 7 active vertices and adjacency mask 111983. -/
noncomputable def group7Mask111983 : List PatternKey := [⟨7, 111983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 111983, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111983, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_111983_valid : ∀ k ∈ group7Mask111983, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (111983 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 37127. -/
noncomputable def v37127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 0 ⟨7, 111983, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37128. -/
noncomputable def v37128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 1 ⟨7, 111983, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37129. -/
noncomputable def v37129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 2 ⟨7, 111983, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37130. -/
noncomputable def v37130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 3 ⟨7, 111983, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37131. -/
noncomputable def v37131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 4 ⟨7, 111983, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37132. -/
noncomputable def v37132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 5 ⟨7, 111983, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37133. -/
noncomputable def v37133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 6 ⟨7, 111983, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37134. -/
noncomputable def v37134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 7 ⟨7, 111983, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37135. -/
noncomputable def v37135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 8 ⟨7, 111983, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37136. -/
noncomputable def v37136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 9 ⟨7, 111983, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37137. -/
noncomputable def v37137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 10 ⟨7, 111983, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37138. -/
noncomputable def v37138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 11 ⟨7, 111983, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37139. -/
noncomputable def v37139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 12 ⟨7, 111983, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37140. -/
noncomputable def v37140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 13 ⟨7, 111983, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37141. -/
noncomputable def v37141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 14 ⟨7, 111983, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37142. -/
noncomputable def v37142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 15 ⟨7, 111983, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37143. -/
noncomputable def v37143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 16 ⟨7, 111983, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37144. -/
noncomputable def v37144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 17 ⟨7, 111983, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37145. -/
noncomputable def v37145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 18 ⟨7, 111983, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37146. -/
noncomputable def v37146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 19 ⟨7, 111983, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37147. -/
noncomputable def v37147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 20 ⟨7, 111983, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37148. -/
noncomputable def v37148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 21 ⟨7, 111983, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37149. -/
noncomputable def v37149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 22 ⟨7, 111983, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37150. -/
noncomputable def v37150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 23 ⟨7, 111983, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37151. -/
noncomputable def v37151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 24 ⟨7, 111983, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37152. -/
noncomputable def v37152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 25 ⟨7, 111983, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37153. -/
noncomputable def v37153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 26 ⟨7, 111983, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37154. -/
noncomputable def v37154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 27 ⟨7, 111983, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37155. -/
noncomputable def v37155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 28 ⟨7, 111983, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37156. -/
noncomputable def v37156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 29 ⟨7, 111983, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37157. -/
noncomputable def v37157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 30 ⟨7, 111983, 2, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37158. -/
noncomputable def v37158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 31 ⟨7, 111983, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37159. -/
noncomputable def v37159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 32 ⟨7, 111983, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37160. -/
noncomputable def v37160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 33 ⟨7, 111983, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37161. -/
noncomputable def v37161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 34 ⟨7, 111983, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37162. -/
noncomputable def v37162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 35 ⟨7, 111983, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37163. -/
noncomputable def v37163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 36 ⟨7, 111983, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37164. -/
noncomputable def v37164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 37 ⟨7, 111983, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37165. -/
noncomputable def v37165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 38 ⟨7, 111983, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37166. -/
noncomputable def v37166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 39 ⟨7, 111983, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37167. -/
noncomputable def v37167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 40 ⟨7, 111983, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37168. -/
noncomputable def v37168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 41 ⟨7, 111983, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37169. -/
noncomputable def v37169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 42 ⟨7, 111983, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37170. -/
noncomputable def v37170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 43 ⟨7, 111983, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37171. -/
noncomputable def v37171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 44 ⟨7, 111983, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37172. -/
noncomputable def v37172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 45 ⟨7, 111983, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37173. -/
noncomputable def v37173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 46 ⟨7, 111983, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37174. -/
noncomputable def v37174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 47 ⟨7, 111983, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37175. -/
noncomputable def v37175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 48 ⟨7, 111983, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37176. -/
noncomputable def v37176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 49 ⟨7, 111983, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37177. -/
noncomputable def v37177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 50 ⟨7, 111983, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37178. -/
noncomputable def v37178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 51 ⟨7, 111983, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37179. -/
noncomputable def v37179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 52 ⟨7, 111983, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37180. -/
noncomputable def v37180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 53 ⟨7, 111983, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37181. -/
noncomputable def v37181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 54 ⟨7, 111983, 6, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37182. -/
noncomputable def v37182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 55 ⟨7, 111983, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37183. -/
noncomputable def v37183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 56 ⟨7, 111983, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37184. -/
noncomputable def v37184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 57 ⟨7, 111983, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37185. -/
noncomputable def v37185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 58 ⟨7, 111983, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37186. -/
noncomputable def v37186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 59 ⟨7, 111983, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37187. -/
noncomputable def v37187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 60 ⟨7, 111983, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37188. -/
noncomputable def v37188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 61 ⟨7, 111983, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37189. -/
noncomputable def v37189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 62 ⟨7, 111983, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37190. -/
noncomputable def v37190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 63 ⟨7, 111983, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37191. -/
noncomputable def v37191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 64 ⟨7, 111983, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37192. -/
noncomputable def v37192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 65 ⟨7, 111983, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37193. -/
noncomputable def v37193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 66 ⟨7, 111983, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37194. -/
noncomputable def v37194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 67 ⟨7, 111983, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37195. -/
noncomputable def v37195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 68 ⟨7, 111983, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37196. -/
noncomputable def v37196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 69 ⟨7, 111983, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37197. -/
noncomputable def v37197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 70 ⟨7, 111983, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37198. -/
noncomputable def v37198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 71 ⟨7, 111983, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37199. -/
noncomputable def v37199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 72 ⟨7, 111983, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37200. -/
noncomputable def v37200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 73 ⟨7, 111983, 13, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37201. -/
noncomputable def v37201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 74 ⟨7, 111983, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37202. -/
noncomputable def v37202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 75 ⟨7, 111983, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37203. -/
noncomputable def v37203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 76 ⟨7, 111983, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37204. -/
noncomputable def v37204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111983 group7_111983_valid 77 ⟨7, 111983, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 111988. -/
noncomputable def group7Mask111988 : List PatternKey := [⟨7, 111988, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 111988, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111988, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111988, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111988, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111988, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111988, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111988, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111988, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111988, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111988, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111988, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111988, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111988, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111988, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111988, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111988, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111988, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111988, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111988, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_111988_valid : ∀ k ∈ group7Mask111988, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (111988 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 37205. -/
noncomputable def v37205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111988 group7_111988_valid 0 ⟨7, 111988, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37206. -/
noncomputable def v37206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111988 group7_111988_valid 1 ⟨7, 111988, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37207. -/
noncomputable def v37207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111988 group7_111988_valid 2 ⟨7, 111988, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37208. -/
noncomputable def v37208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111988 group7_111988_valid 3 ⟨7, 111988, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37209. -/
noncomputable def v37209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111988 group7_111988_valid 4 ⟨7, 111988, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37210. -/
noncomputable def v37210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111988 group7_111988_valid 5 ⟨7, 111988, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37211. -/
noncomputable def v37211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111988 group7_111988_valid 6 ⟨7, 111988, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37212. -/
noncomputable def v37212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111988 group7_111988_valid 7 ⟨7, 111988, 2, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37213. -/
noncomputable def v37213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111988 group7_111988_valid 8 ⟨7, 111988, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37214. -/
noncomputable def v37214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111988 group7_111988_valid 9 ⟨7, 111988, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37215. -/
noncomputable def v37215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111988 group7_111988_valid 10 ⟨7, 111988, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37216. -/
noncomputable def v37216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111988 group7_111988_valid 11 ⟨7, 111988, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37217. -/
noncomputable def v37217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111988 group7_111988_valid 12 ⟨7, 111988, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37218. -/
noncomputable def v37218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111988 group7_111988_valid 13 ⟨7, 111988, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37219. -/
noncomputable def v37219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111988 group7_111988_valid 14 ⟨7, 111988, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37220. -/
noncomputable def v37220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111988 group7_111988_valid 15 ⟨7, 111988, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37221. -/
noncomputable def v37221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111988 group7_111988_valid 16 ⟨7, 111988, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37222. -/
noncomputable def v37222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111988 group7_111988_valid 17 ⟨7, 111988, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37223. -/
noncomputable def v37223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111988 group7_111988_valid 18 ⟨7, 111988, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37224. -/
noncomputable def v37224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111988 group7_111988_valid 19 ⟨7, 111988, 13, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 111989. -/
noncomputable def group7Mask111989 : List PatternKey := [⟨7, 111989, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 111989, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111989, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111989, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111989, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111989, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111989, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111989, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111989, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111989, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111989, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111989, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111989, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111989, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111989, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111989, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111989, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111989, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111989, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111989, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111989, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111989, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111989, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111989, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111989, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_111989_valid : ∀ k ∈ group7Mask111989, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (111989 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 37225. -/
noncomputable def v37225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111989 group7_111989_valid 0 ⟨7, 111989, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37226. -/
noncomputable def v37226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111989 group7_111989_valid 1 ⟨7, 111989, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37227. -/
noncomputable def v37227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111989 group7_111989_valid 2 ⟨7, 111989, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37228. -/
noncomputable def v37228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111989 group7_111989_valid 3 ⟨7, 111989, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37229. -/
noncomputable def v37229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111989 group7_111989_valid 4 ⟨7, 111989, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37230. -/
noncomputable def v37230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111989 group7_111989_valid 5 ⟨7, 111989, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37231. -/
noncomputable def v37231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111989 group7_111989_valid 6 ⟨7, 111989, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37232. -/
noncomputable def v37232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111989 group7_111989_valid 7 ⟨7, 111989, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37233. -/
noncomputable def v37233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111989 group7_111989_valid 8 ⟨7, 111989, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37234. -/
noncomputable def v37234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111989 group7_111989_valid 9 ⟨7, 111989, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37235. -/
noncomputable def v37235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111989 group7_111989_valid 10 ⟨7, 111989, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37236. -/
noncomputable def v37236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111989 group7_111989_valid 11 ⟨7, 111989, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37237. -/
noncomputable def v37237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111989 group7_111989_valid 12 ⟨7, 111989, 2, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37238. -/
noncomputable def v37238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111989 group7_111989_valid 13 ⟨7, 111989, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37239. -/
noncomputable def v37239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111989 group7_111989_valid 14 ⟨7, 111989, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37240. -/
noncomputable def v37240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111989 group7_111989_valid 15 ⟨7, 111989, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37241. -/
noncomputable def v37241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111989 group7_111989_valid 16 ⟨7, 111989, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37242. -/
noncomputable def v37242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111989 group7_111989_valid 17 ⟨7, 111989, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37243. -/
noncomputable def v37243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111989 group7_111989_valid 18 ⟨7, 111989, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37244. -/
noncomputable def v37244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111989 group7_111989_valid 19 ⟨7, 111989, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37245. -/
noncomputable def v37245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111989 group7_111989_valid 20 ⟨7, 111989, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37246. -/
noncomputable def v37246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111989 group7_111989_valid 21 ⟨7, 111989, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37247. -/
noncomputable def v37247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111989 group7_111989_valid 22 ⟨7, 111989, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37248. -/
noncomputable def v37248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111989 group7_111989_valid 23 ⟨7, 111989, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37249. -/
noncomputable def v37249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111989 group7_111989_valid 24 ⟨7, 111989, 13, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37250. -/
noncomputable def v37250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 0 ⟨7, 111990, 1, 1, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37251. -/
noncomputable def v37251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 1 ⟨7, 111990, 1, 2, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37252. -/
noncomputable def v37252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 2 ⟨7, 111990, 1, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37253. -/
noncomputable def v37253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 3 ⟨7, 111990, 1, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37254. -/
noncomputable def v37254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 4 ⟨7, 111990, 1, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37255. -/
noncomputable def v37255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 5 ⟨7, 111990, 1, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37256. -/
noncomputable def v37256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 6 ⟨7, 111990, 1, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37257. -/
noncomputable def v37257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 7 ⟨7, 111990, 1, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37258. -/
noncomputable def v37258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 8 ⟨7, 111990, 1, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37259. -/
noncomputable def v37259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 9 ⟨7, 111990, 1, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37260. -/
noncomputable def v37260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 10 ⟨7, 111990, 1, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37261. -/
noncomputable def v37261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 11 ⟨7, 111990, 2, 2, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37262. -/
noncomputable def v37262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 12 ⟨7, 111990, 2, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37263. -/
noncomputable def v37263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 13 ⟨7, 111990, 2, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37264. -/
noncomputable def v37264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 14 ⟨7, 111990, 2, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37265. -/
noncomputable def v37265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 15 ⟨7, 111990, 2, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37266. -/
noncomputable def v37266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 16 ⟨7, 111990, 2, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37267. -/
noncomputable def v37267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 17 ⟨7, 111990, 2, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37268. -/
noncomputable def v37268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 18 ⟨7, 111990, 2, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37269. -/
noncomputable def v37269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 19 ⟨7, 111990, 2, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37270. -/
noncomputable def v37270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 20 ⟨7, 111990, 2, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37271. -/
noncomputable def v37271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 21 ⟨7, 111990, 4, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37272. -/
noncomputable def v37272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 22 ⟨7, 111990, 4, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37273. -/
noncomputable def v37273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 23 ⟨7, 111990, 4, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37274. -/
noncomputable def v37274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 24 ⟨7, 111990, 4, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37275. -/
noncomputable def v37275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 25 ⟨7, 111990, 4, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37276. -/
noncomputable def v37276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 26 ⟨7, 111990, 4, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37277. -/
noncomputable def v37277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 27 ⟨7, 111990, 4, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37278. -/
noncomputable def v37278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 28 ⟨7, 111990, 4, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37279. -/
noncomputable def v37279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 29 ⟨7, 111990, 4, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37280. -/
noncomputable def v37280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 30 ⟨7, 111990, 5, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37281. -/
noncomputable def v37281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 31 ⟨7, 111990, 5, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37282. -/
noncomputable def v37282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 32 ⟨7, 111990, 5, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37283. -/
noncomputable def v37283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 33 ⟨7, 111990, 5, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37284. -/
noncomputable def v37284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 34 ⟨7, 111990, 5, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37285. -/
noncomputable def v37285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 35 ⟨7, 111990, 5, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37286. -/
noncomputable def v37286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 36 ⟨7, 111990, 5, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37287. -/
noncomputable def v37287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 37 ⟨7, 111990, 5, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37288. -/
noncomputable def v37288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 38 ⟨7, 111990, 6, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37289. -/
noncomputable def v37289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 39 ⟨7, 111990, 6, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37290. -/
noncomputable def v37290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 40 ⟨7, 111990, 6, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37291. -/
noncomputable def v37291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 41 ⟨7, 111990, 6, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37292. -/
noncomputable def v37292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 42 ⟨7, 111990, 6, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37293. -/
noncomputable def v37293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 43 ⟨7, 111990, 6, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37294. -/
noncomputable def v37294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 44 ⟨7, 111990, 6, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37295. -/
noncomputable def v37295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 45 ⟨7, 111990, 8, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37296. -/
noncomputable def v37296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 46 ⟨7, 111990, 8, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37297. -/
noncomputable def v37297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 47 ⟨7, 111990, 8, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37298. -/
noncomputable def v37298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 48 ⟨7, 111990, 8, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37299. -/
noncomputable def v37299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 49 ⟨7, 111990, 8, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37300. -/
noncomputable def v37300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 50 ⟨7, 111990, 8, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37301. -/
noncomputable def v37301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 51 ⟨7, 111990, 10, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37302. -/
noncomputable def v37302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 52 ⟨7, 111990, 10, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37303. -/
noncomputable def v37303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 53 ⟨7, 111990, 10, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37304. -/
noncomputable def v37304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 54 ⟨7, 111990, 10, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37305. -/
noncomputable def v37305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 55 ⟨7, 111990, 10, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37306. -/
noncomputable def v37306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 56 ⟨7, 111990, 12, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37307. -/
noncomputable def v37307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 57 ⟨7, 111990, 12, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37308. -/
noncomputable def v37308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 58 ⟨7, 111990, 12, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37309. -/
noncomputable def v37309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 59 ⟨7, 111990, 12, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37310. -/
noncomputable def v37310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 60 ⟨7, 111990, 13, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37311. -/
noncomputable def v37311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 61 ⟨7, 111990, 13, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37312. -/
noncomputable def v37312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 62 ⟨7, 111990, 13, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37313. -/
noncomputable def v37313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 63 ⟨7, 111990, 15, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37314. -/
noncomputable def v37314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 64 ⟨7, 111990, 15, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37315. -/
noncomputable def v37315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990
    EN.Certificate.ReplayTargetKeys.Mask0111990.keys111990_valid 65 ⟨7, 111990, 16, 16, #[0, 0,
    0, 0, 0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 111991. -/
noncomputable def group7Mask111991 : List PatternKey := [⟨7, 111991, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 111991, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111991, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_111991_valid : ∀ k ∈ group7Mask111991, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (111991 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 37316. -/
noncomputable def v37316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 0 ⟨7, 111991, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37317. -/
noncomputable def v37317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 1 ⟨7, 111991, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37318. -/
noncomputable def v37318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 2 ⟨7, 111991, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37319. -/
noncomputable def v37319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 3 ⟨7, 111991, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37320. -/
noncomputable def v37320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 4 ⟨7, 111991, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37321. -/
noncomputable def v37321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 5 ⟨7, 111991, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37322. -/
noncomputable def v37322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 6 ⟨7, 111991, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37323. -/
noncomputable def v37323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 7 ⟨7, 111991, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37324. -/
noncomputable def v37324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 8 ⟨7, 111991, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37325. -/
noncomputable def v37325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 9 ⟨7, 111991, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37326. -/
noncomputable def v37326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 10 ⟨7, 111991, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37327. -/
noncomputable def v37327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 11 ⟨7, 111991, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37328. -/
noncomputable def v37328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 12 ⟨7, 111991, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37329. -/
noncomputable def v37329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 13 ⟨7, 111991, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37330. -/
noncomputable def v37330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 14 ⟨7, 111991, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37331. -/
noncomputable def v37331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 15 ⟨7, 111991, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37332. -/
noncomputable def v37332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 16 ⟨7, 111991, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37333. -/
noncomputable def v37333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 17 ⟨7, 111991, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37334. -/
noncomputable def v37334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 18 ⟨7, 111991, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37335. -/
noncomputable def v37335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 19 ⟨7, 111991, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37336. -/
noncomputable def v37336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 20 ⟨7, 111991, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37337. -/
noncomputable def v37337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 21 ⟨7, 111991, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37338. -/
noncomputable def v37338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 22 ⟨7, 111991, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37339. -/
noncomputable def v37339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 23 ⟨7, 111991, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37340. -/
noncomputable def v37340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 24 ⟨7, 111991, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37341. -/
noncomputable def v37341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 25 ⟨7, 111991, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37342. -/
noncomputable def v37342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 26 ⟨7, 111991, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37343. -/
noncomputable def v37343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 27 ⟨7, 111991, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37344. -/
noncomputable def v37344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 28 ⟨7, 111991, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37345. -/
noncomputable def v37345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 29 ⟨7, 111991, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37346. -/
noncomputable def v37346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 30 ⟨7, 111991, 2, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37347. -/
noncomputable def v37347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 31 ⟨7, 111991, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37348. -/
noncomputable def v37348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 32 ⟨7, 111991, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37349. -/
noncomputable def v37349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 33 ⟨7, 111991, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37350. -/
noncomputable def v37350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 34 ⟨7, 111991, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37351. -/
noncomputable def v37351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 35 ⟨7, 111991, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37352. -/
noncomputable def v37352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 36 ⟨7, 111991, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37353. -/
noncomputable def v37353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 37 ⟨7, 111991, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37354. -/
noncomputable def v37354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 38 ⟨7, 111991, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37355. -/
noncomputable def v37355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 39 ⟨7, 111991, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37356. -/
noncomputable def v37356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 40 ⟨7, 111991, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37357. -/
noncomputable def v37357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 41 ⟨7, 111991, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37358. -/
noncomputable def v37358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 42 ⟨7, 111991, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37359. -/
noncomputable def v37359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 43 ⟨7, 111991, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37360. -/
noncomputable def v37360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 44 ⟨7, 111991, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37361. -/
noncomputable def v37361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 45 ⟨7, 111991, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37362. -/
noncomputable def v37362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 46 ⟨7, 111991, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37363. -/
noncomputable def v37363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 47 ⟨7, 111991, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37364. -/
noncomputable def v37364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 48 ⟨7, 111991, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37365. -/
noncomputable def v37365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 49 ⟨7, 111991, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37366. -/
noncomputable def v37366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 50 ⟨7, 111991, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37367. -/
noncomputable def v37367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 51 ⟨7, 111991, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37368. -/
noncomputable def v37368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 52 ⟨7, 111991, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37369. -/
noncomputable def v37369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 53 ⟨7, 111991, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37370. -/
noncomputable def v37370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 54 ⟨7, 111991, 6, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37371. -/
noncomputable def v37371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 55 ⟨7, 111991, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37372. -/
noncomputable def v37372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 56 ⟨7, 111991, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37373. -/
noncomputable def v37373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 57 ⟨7, 111991, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37374. -/
noncomputable def v37374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 58 ⟨7, 111991, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37375. -/
noncomputable def v37375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 59 ⟨7, 111991, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37376. -/
noncomputable def v37376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 60 ⟨7, 111991, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37377. -/
noncomputable def v37377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 61 ⟨7, 111991, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37378. -/
noncomputable def v37378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 62 ⟨7, 111991, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37379. -/
noncomputable def v37379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 63 ⟨7, 111991, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37380. -/
noncomputable def v37380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 64 ⟨7, 111991, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37381. -/
noncomputable def v37381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 65 ⟨7, 111991, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37382. -/
noncomputable def v37382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 66 ⟨7, 111991, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37383. -/
noncomputable def v37383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 67 ⟨7, 111991, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37384. -/
noncomputable def v37384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 68 ⟨7, 111991, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37385. -/
noncomputable def v37385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 69 ⟨7, 111991, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37386. -/
noncomputable def v37386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 70 ⟨7, 111991, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37387. -/
noncomputable def v37387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 71 ⟨7, 111991, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37388. -/
noncomputable def v37388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 72 ⟨7, 111991, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37389. -/
noncomputable def v37389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 73 ⟨7, 111991, 13, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37390. -/
noncomputable def v37390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 74 ⟨7, 111991, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37391. -/
noncomputable def v37391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 75 ⟨7, 111991, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37392. -/
noncomputable def v37392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 76 ⟨7, 111991, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37393. -/
noncomputable def v37393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111991 group7_111991_valid 77 ⟨7, 111991, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 111998. -/
noncomputable def group7Mask111998 : List PatternKey := [⟨7, 111998, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 111998, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111998, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111998, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111998, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111998, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111998, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111998, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111998, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111998, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111998, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111998, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111998, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111998, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111998, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111998, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111998, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111998, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111998, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111998, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111998, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111998, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111998, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111998, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111998, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111998, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111998, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111998, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111998, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111998, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111998, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111998, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111998, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111998, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111998, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111998, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111998, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111998, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111998, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111998, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111998, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111998, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111998, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111998, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111998, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111998, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_111998_valid : ∀ k ∈ group7Mask111998, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (111998 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 37394. -/
noncomputable def v37394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 0 ⟨7, 111998, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37395. -/
noncomputable def v37395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 1 ⟨7, 111998, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37396. -/
noncomputable def v37396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 2 ⟨7, 111998, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37397. -/
noncomputable def v37397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 3 ⟨7, 111998, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37398. -/
noncomputable def v37398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 4 ⟨7, 111998, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37399. -/
noncomputable def v37399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 5 ⟨7, 111998, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37400. -/
noncomputable def v37400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 6 ⟨7, 111998, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37401. -/
noncomputable def v37401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 7 ⟨7, 111998, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37402. -/
noncomputable def v37402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 8 ⟨7, 111998, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37403. -/
noncomputable def v37403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 9 ⟨7, 111998, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37404. -/
noncomputable def v37404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 10 ⟨7, 111998, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37405. -/
noncomputable def v37405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 11 ⟨7, 111998, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37406. -/
noncomputable def v37406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 12 ⟨7, 111998, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37407. -/
noncomputable def v37407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 13 ⟨7, 111998, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37408. -/
noncomputable def v37408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 14 ⟨7, 111998, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37409. -/
noncomputable def v37409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 15 ⟨7, 111998, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37410. -/
noncomputable def v37410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 16 ⟨7, 111998, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37411. -/
noncomputable def v37411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 17 ⟨7, 111998, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37412. -/
noncomputable def v37412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 18 ⟨7, 111998, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37413. -/
noncomputable def v37413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 19 ⟨7, 111998, 2, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37414. -/
noncomputable def v37414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 20 ⟨7, 111998, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37415. -/
noncomputable def v37415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 21 ⟨7, 111998, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37416. -/
noncomputable def v37416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 22 ⟨7, 111998, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37417. -/
noncomputable def v37417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 23 ⟨7, 111998, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37418. -/
noncomputable def v37418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 24 ⟨7, 111998, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37419. -/
noncomputable def v37419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 25 ⟨7, 111998, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37420. -/
noncomputable def v37420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 26 ⟨7, 111998, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37421. -/
noncomputable def v37421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 27 ⟨7, 111998, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37422. -/
noncomputable def v37422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 28 ⟨7, 111998, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37423. -/
noncomputable def v37423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 29 ⟨7, 111998, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37424. -/
noncomputable def v37424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 30 ⟨7, 111998, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37425. -/
noncomputable def v37425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 31 ⟨7, 111998, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37426. -/
noncomputable def v37426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 32 ⟨7, 111998, 6, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37427. -/
noncomputable def v37427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 33 ⟨7, 111998, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37428. -/
noncomputable def v37428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 34 ⟨7, 111998, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37429. -/
noncomputable def v37429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 35 ⟨7, 111998, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37430. -/
noncomputable def v37430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 36 ⟨7, 111998, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37431. -/
noncomputable def v37431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 37 ⟨7, 111998, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37432. -/
noncomputable def v37432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 38 ⟨7, 111998, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37433. -/
noncomputable def v37433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 39 ⟨7, 111998, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37434. -/
noncomputable def v37434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 40 ⟨7, 111998, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37435. -/
noncomputable def v37435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 41 ⟨7, 111998, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37436. -/
noncomputable def v37436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 42 ⟨7, 111998, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37437. -/
noncomputable def v37437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 43 ⟨7, 111998, 13, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37438. -/
noncomputable def v37438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 44 ⟨7, 111998, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37439. -/
noncomputable def v37439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111998 group7_111998_valid 45 ⟨7, 111998, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 111999. -/
noncomputable def group7Mask111999 : List PatternKey := [⟨7, 111999, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 111999, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111999, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111999, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111999, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111999, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111999, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111999, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111999, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111999, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111999, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111999, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111999, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111999, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111999, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111999, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111999, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111999, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111999, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111999, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111999, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111999, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111999, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111999, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111999, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111999, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111999, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    111999, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_111999_valid : ∀ k ∈ group7Mask111999, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (111999 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 37440. -/
noncomputable def v37440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 0 ⟨7, 111999, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37441. -/
noncomputable def v37441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 1 ⟨7, 111999, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37442. -/
noncomputable def v37442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 2 ⟨7, 111999, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37443. -/
noncomputable def v37443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 3 ⟨7, 111999, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37444. -/
noncomputable def v37444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 4 ⟨7, 111999, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37445. -/
noncomputable def v37445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 5 ⟨7, 111999, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37446. -/
noncomputable def v37446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 6 ⟨7, 111999, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37447. -/
noncomputable def v37447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 7 ⟨7, 111999, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37448. -/
noncomputable def v37448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 8 ⟨7, 111999, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37449. -/
noncomputable def v37449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 9 ⟨7, 111999, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37450. -/
noncomputable def v37450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 10 ⟨7, 111999, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37451. -/
noncomputable def v37451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 11 ⟨7, 111999, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37452. -/
noncomputable def v37452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 12 ⟨7, 111999, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37453. -/
noncomputable def v37453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 13 ⟨7, 111999, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37454. -/
noncomputable def v37454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 14 ⟨7, 111999, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37455. -/
noncomputable def v37455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 15 ⟨7, 111999, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37456. -/
noncomputable def v37456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 16 ⟨7, 111999, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37457. -/
noncomputable def v37457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 17 ⟨7, 111999, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37458. -/
noncomputable def v37458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 18 ⟨7, 111999, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37459. -/
noncomputable def v37459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 19 ⟨7, 111999, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37460. -/
noncomputable def v37460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 20 ⟨7, 111999, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37461. -/
noncomputable def v37461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 21 ⟨7, 111999, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37462. -/
noncomputable def v37462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 22 ⟨7, 111999, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37463. -/
noncomputable def v37463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 23 ⟨7, 111999, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37464. -/
noncomputable def v37464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 24 ⟨7, 111999, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37465. -/
noncomputable def v37465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 25 ⟨7, 111999, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37466. -/
noncomputable def v37466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 26 ⟨7, 111999, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37467. -/
noncomputable def v37467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 27 ⟨7, 111999, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37468. -/
noncomputable def v37468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 28 ⟨7, 111999, 2, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37469. -/
noncomputable def v37469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 29 ⟨7, 111999, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37470. -/
noncomputable def v37470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 30 ⟨7, 111999, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37471. -/
noncomputable def v37471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 31 ⟨7, 111999, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37472. -/
noncomputable def v37472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 32 ⟨7, 111999, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37473. -/
noncomputable def v37473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 33 ⟨7, 111999, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37474. -/
noncomputable def v37474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 34 ⟨7, 111999, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37475. -/
noncomputable def v37475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 35 ⟨7, 111999, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37476. -/
noncomputable def v37476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 36 ⟨7, 111999, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37477. -/
noncomputable def v37477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 37 ⟨7, 111999, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37478. -/
noncomputable def v37478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 38 ⟨7, 111999, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37479. -/
noncomputable def v37479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 39 ⟨7, 111999, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37480. -/
noncomputable def v37480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 40 ⟨7, 111999, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37481. -/
noncomputable def v37481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 41 ⟨7, 111999, 6, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37482. -/
noncomputable def v37482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 42 ⟨7, 111999, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37483. -/
noncomputable def v37483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 43 ⟨7, 111999, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37484. -/
noncomputable def v37484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 44 ⟨7, 111999, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37485. -/
noncomputable def v37485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 45 ⟨7, 111999, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37486. -/
noncomputable def v37486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 46 ⟨7, 111999, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37487. -/
noncomputable def v37487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 47 ⟨7, 111999, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37488. -/
noncomputable def v37488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 48 ⟨7, 111999, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37489. -/
noncomputable def v37489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 49 ⟨7, 111999, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37490. -/
noncomputable def v37490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 50 ⟨7, 111999, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37491. -/
noncomputable def v37491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 51 ⟨7, 111999, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37492. -/
noncomputable def v37492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 52 ⟨7, 111999, 13, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37493. -/
noncomputable def v37493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 53 ⟨7, 111999, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37494. -/
noncomputable def v37494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask111999 group7_111999_valid 54 ⟨7, 111999, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 112110. -/
noncomputable def group7Mask112110 : List PatternKey := [⟨7, 112110, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 112110, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112110, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112110, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112110, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112110, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112110, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112110, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112110, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112110, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112110, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112110, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112110, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112110, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112110, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112110, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_112110_valid : ∀ k ∈ group7Mask112110, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (112110 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 37495. -/
noncomputable def v37495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112110 group7_112110_valid 0 ⟨7, 112110, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37496. -/
noncomputable def v37496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112110 group7_112110_valid 1 ⟨7, 112110, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37497. -/
noncomputable def v37497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112110 group7_112110_valid 2 ⟨7, 112110, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37498. -/
noncomputable def v37498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112110 group7_112110_valid 3 ⟨7, 112110, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37499. -/
noncomputable def v37499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112110 group7_112110_valid 4 ⟨7, 112110, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37500. -/
noncomputable def v37500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112110 group7_112110_valid 5 ⟨7, 112110, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37501. -/
noncomputable def v37501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112110 group7_112110_valid 6 ⟨7, 112110, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37502. -/
noncomputable def v37502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112110 group7_112110_valid 7 ⟨7, 112110, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37503. -/
noncomputable def v37503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112110 group7_112110_valid 8 ⟨7, 112110, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37504. -/
noncomputable def v37504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112110 group7_112110_valid 9 ⟨7, 112110, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37505. -/
noncomputable def v37505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112110 group7_112110_valid 10 ⟨7, 112110, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37506. -/
noncomputable def v37506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112110 group7_112110_valid 11 ⟨7, 112110, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37507. -/
noncomputable def v37507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112110 group7_112110_valid 12 ⟨7, 112110, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37508. -/
noncomputable def v37508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112110 group7_112110_valid 13 ⟨7, 112110, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37509. -/
noncomputable def v37509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112110 group7_112110_valid 14 ⟨7, 112110, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37510. -/
noncomputable def v37510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112110 group7_112110_valid 15 ⟨7, 112110, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 112111. -/
noncomputable def group7Mask112111 : List PatternKey := [⟨7, 112111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 112111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112111, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112111, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112111, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112111, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112111, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112111, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112111, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112111, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112111, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112111, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112111, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112111, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112111, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112111, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112111, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112111, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112111, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112111, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112111, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112111, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112111, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112111, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112111, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112111, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112111, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112111, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112111, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112111, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112111, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112111, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112111, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_112111_valid : ∀ k ∈ group7Mask112111, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (112111 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 37511. -/
noncomputable def v37511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 0 ⟨7, 112111, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37512. -/
noncomputable def v37512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 1 ⟨7, 112111, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37513. -/
noncomputable def v37513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 2 ⟨7, 112111, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37514. -/
noncomputable def v37514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 3 ⟨7, 112111, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37515. -/
noncomputable def v37515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 4 ⟨7, 112111, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37516. -/
noncomputable def v37516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 5 ⟨7, 112111, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37517. -/
noncomputable def v37517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 6 ⟨7, 112111, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37518. -/
noncomputable def v37518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 7 ⟨7, 112111, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37519. -/
noncomputable def v37519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 8 ⟨7, 112111, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37520. -/
noncomputable def v37520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 9 ⟨7, 112111, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37521. -/
noncomputable def v37521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 10 ⟨7, 112111, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37522. -/
noncomputable def v37522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 11 ⟨7, 112111, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37523. -/
noncomputable def v37523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 12 ⟨7, 112111, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37524. -/
noncomputable def v37524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 13 ⟨7, 112111, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37525. -/
noncomputable def v37525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 14 ⟨7, 112111, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37526. -/
noncomputable def v37526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 15 ⟨7, 112111, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37527. -/
noncomputable def v37527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 16 ⟨7, 112111, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37528. -/
noncomputable def v37528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 17 ⟨7, 112111, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37529. -/
noncomputable def v37529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 18 ⟨7, 112111, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37530. -/
noncomputable def v37530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 19 ⟨7, 112111, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37531. -/
noncomputable def v37531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 20 ⟨7, 112111, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37532. -/
noncomputable def v37532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 21 ⟨7, 112111, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37533. -/
noncomputable def v37533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 22 ⟨7, 112111, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37534. -/
noncomputable def v37534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 23 ⟨7, 112111, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37535. -/
noncomputable def v37535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 24 ⟨7, 112111, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37536. -/
noncomputable def v37536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 25 ⟨7, 112111, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37537. -/
noncomputable def v37537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 26 ⟨7, 112111, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37538. -/
noncomputable def v37538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 27 ⟨7, 112111, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37539. -/
noncomputable def v37539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 28 ⟨7, 112111, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37540. -/
noncomputable def v37540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 29 ⟨7, 112111, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37541. -/
noncomputable def v37541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 30 ⟨7, 112111, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37542. -/
noncomputable def v37542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 31 ⟨7, 112111, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37543. -/
noncomputable def v37543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 32 ⟨7, 112111, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37544. -/
noncomputable def v37544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112111 group7_112111_valid 33 ⟨7, 112111, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 112118. -/
noncomputable def group7Mask112118 : List PatternKey := [⟨7, 112118, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 112118, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112118, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112118, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112118, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112118, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112118, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112118, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112118, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112118, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112118, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112118, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112118, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112118, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112118, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112118, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112118, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112118, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112118, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112118, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112118, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112118, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112118, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112118, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112118, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112118, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_112118_valid : ∀ k ∈ group7Mask112118, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (112118 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 37545. -/
noncomputable def v37545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112118 group7_112118_valid 0 ⟨7, 112118, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37546. -/
noncomputable def v37546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112118 group7_112118_valid 1 ⟨7, 112118, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37547. -/
noncomputable def v37547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112118 group7_112118_valid 2 ⟨7, 112118, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37548. -/
noncomputable def v37548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112118 group7_112118_valid 3 ⟨7, 112118, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37549. -/
noncomputable def v37549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112118 group7_112118_valid 4 ⟨7, 112118, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37550. -/
noncomputable def v37550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112118 group7_112118_valid 5 ⟨7, 112118, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37551. -/
noncomputable def v37551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112118 group7_112118_valid 6 ⟨7, 112118, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37552. -/
noncomputable def v37552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112118 group7_112118_valid 7 ⟨7, 112118, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37553. -/
noncomputable def v37553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112118 group7_112118_valid 8 ⟨7, 112118, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37554. -/
noncomputable def v37554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112118 group7_112118_valid 9 ⟨7, 112118, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37555. -/
noncomputable def v37555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112118 group7_112118_valid 10 ⟨7, 112118, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37556. -/
noncomputable def v37556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112118 group7_112118_valid 11 ⟨7, 112118, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37557. -/
noncomputable def v37557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112118 group7_112118_valid 12 ⟨7, 112118, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37558. -/
noncomputable def v37558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112118 group7_112118_valid 13 ⟨7, 112118, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37559. -/
noncomputable def v37559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112118 group7_112118_valid 14 ⟨7, 112118, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37560. -/
noncomputable def v37560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112118 group7_112118_valid 15 ⟨7, 112118, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37561. -/
noncomputable def v37561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112118 group7_112118_valid 16 ⟨7, 112118, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37562. -/
noncomputable def v37562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112118 group7_112118_valid 17 ⟨7, 112118, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37563. -/
noncomputable def v37563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112118 group7_112118_valid 18 ⟨7, 112118, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37564. -/
noncomputable def v37564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112118 group7_112118_valid 19 ⟨7, 112118, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37565. -/
noncomputable def v37565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112118 group7_112118_valid 20 ⟨7, 112118, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37566. -/
noncomputable def v37566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112118 group7_112118_valid 21 ⟨7, 112118, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37567. -/
noncomputable def v37567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112118 group7_112118_valid 22 ⟨7, 112118, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37568. -/
noncomputable def v37568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112118 group7_112118_valid 23 ⟨7, 112118, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37569. -/
noncomputable def v37569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112118 group7_112118_valid 24 ⟨7, 112118, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37570. -/
noncomputable def v37570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112118 group7_112118_valid 25 ⟨7, 112118, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 112119. -/
noncomputable def group7Mask112119 : List PatternKey := [⟨7, 112119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 112119, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112119, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112119, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112119, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112119, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112119, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112119, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112119, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112119, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112119, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112119, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112119, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112119, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112119, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112119, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112119, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112119, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112119, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112119, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112119, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112119, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112119, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112119, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112119, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112119, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112119, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112119, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112119, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112119, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_112119_valid : ∀ k ∈ group7Mask112119, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (112119 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 37571. -/
noncomputable def v37571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112119 group7_112119_valid 0 ⟨7, 112119, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37572. -/
noncomputable def v37572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112119 group7_112119_valid 1 ⟨7, 112119, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37573. -/
noncomputable def v37573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112119 group7_112119_valid 2 ⟨7, 112119, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37574. -/
noncomputable def v37574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112119 group7_112119_valid 3 ⟨7, 112119, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37575. -/
noncomputable def v37575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112119 group7_112119_valid 4 ⟨7, 112119, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37576. -/
noncomputable def v37576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112119 group7_112119_valid 5 ⟨7, 112119, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37577. -/
noncomputable def v37577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112119 group7_112119_valid 6 ⟨7, 112119, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37578. -/
noncomputable def v37578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112119 group7_112119_valid 7 ⟨7, 112119, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37579. -/
noncomputable def v37579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112119 group7_112119_valid 8 ⟨7, 112119, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37580. -/
noncomputable def v37580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112119 group7_112119_valid 9 ⟨7, 112119, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37581. -/
noncomputable def v37581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112119 group7_112119_valid 10 ⟨7, 112119, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37582. -/
noncomputable def v37582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112119 group7_112119_valid 11 ⟨7, 112119, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37583. -/
noncomputable def v37583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112119 group7_112119_valid 12 ⟨7, 112119, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37584. -/
noncomputable def v37584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112119 group7_112119_valid 13 ⟨7, 112119, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37585. -/
noncomputable def v37585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112119 group7_112119_valid 14 ⟨7, 112119, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37586. -/
noncomputable def v37586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112119 group7_112119_valid 15 ⟨7, 112119, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37587. -/
noncomputable def v37587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112119 group7_112119_valid 16 ⟨7, 112119, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37588. -/
noncomputable def v37588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112119 group7_112119_valid 17 ⟨7, 112119, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37589. -/
noncomputable def v37589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112119 group7_112119_valid 18 ⟨7, 112119, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37590. -/
noncomputable def v37590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112119 group7_112119_valid 19 ⟨7, 112119, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37591. -/
noncomputable def v37591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112119 group7_112119_valid 20 ⟨7, 112119, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37592. -/
noncomputable def v37592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112119 group7_112119_valid 21 ⟨7, 112119, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37593. -/
noncomputable def v37593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112119 group7_112119_valid 22 ⟨7, 112119, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37594. -/
noncomputable def v37594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112119 group7_112119_valid 23 ⟨7, 112119, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37595. -/
noncomputable def v37595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112119 group7_112119_valid 24 ⟨7, 112119, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37596. -/
noncomputable def v37596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112119 group7_112119_valid 25 ⟨7, 112119, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37597. -/
noncomputable def v37597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112119 group7_112119_valid 26 ⟨7, 112119, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37598. -/
noncomputable def v37598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112119 group7_112119_valid 27 ⟨7, 112119, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37599. -/
noncomputable def v37599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112119 group7_112119_valid 28 ⟨7, 112119, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37600. -/
noncomputable def v37600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112119 group7_112119_valid 29 ⟨7, 112119, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37601. -/
noncomputable def v37601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112119 group7_112119_valid 30 ⟨7, 112119, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 112122. -/
noncomputable def group7Mask112122 : List PatternKey := [⟨7, 112122, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 112122, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112122, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112122, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112122, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112122, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112122, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112122, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112122, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112122, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112122, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112122, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112122, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112122, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112122, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112122, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112122, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112122, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112122, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112122, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112122, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112122, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112122, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112122, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112122, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112122, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112122, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112122, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112122, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112122, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112122, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112122, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112122, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112122, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112122, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112122, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112122, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112122, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112122, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112122, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112122, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112122, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112122, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_112122_valid : ∀ k ∈ group7Mask112122, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (112122 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 37602. -/
noncomputable def v37602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 0 ⟨7, 112122, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37603. -/
noncomputable def v37603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 1 ⟨7, 112122, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37604. -/
noncomputable def v37604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 2 ⟨7, 112122, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37605. -/
noncomputable def v37605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 3 ⟨7, 112122, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37606. -/
noncomputable def v37606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 4 ⟨7, 112122, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37607. -/
noncomputable def v37607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 5 ⟨7, 112122, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37608. -/
noncomputable def v37608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 6 ⟨7, 112122, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37609. -/
noncomputable def v37609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 7 ⟨7, 112122, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37610. -/
noncomputable def v37610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 8 ⟨7, 112122, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37611. -/
noncomputable def v37611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 9 ⟨7, 112122, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37612. -/
noncomputable def v37612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 10 ⟨7, 112122, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37613. -/
noncomputable def v37613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 11 ⟨7, 112122, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37614. -/
noncomputable def v37614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 12 ⟨7, 112122, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37615. -/
noncomputable def v37615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 13 ⟨7, 112122, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37616. -/
noncomputable def v37616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 14 ⟨7, 112122, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37617. -/
noncomputable def v37617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 15 ⟨7, 112122, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37618. -/
noncomputable def v37618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 16 ⟨7, 112122, 3, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37619. -/
noncomputable def v37619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 17 ⟨7, 112122, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37620. -/
noncomputable def v37620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 18 ⟨7, 112122, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37621. -/
noncomputable def v37621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 19 ⟨7, 112122, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37622. -/
noncomputable def v37622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 20 ⟨7, 112122, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37623. -/
noncomputable def v37623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 21 ⟨7, 112122, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37624. -/
noncomputable def v37624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 22 ⟨7, 112122, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37625. -/
noncomputable def v37625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 23 ⟨7, 112122, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37626. -/
noncomputable def v37626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 24 ⟨7, 112122, 4, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37627. -/
noncomputable def v37627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 25 ⟨7, 112122, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37628. -/
noncomputable def v37628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 26 ⟨7, 112122, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37629. -/
noncomputable def v37629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 27 ⟨7, 112122, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37630. -/
noncomputable def v37630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 28 ⟨7, 112122, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37631. -/
noncomputable def v37631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 29 ⟨7, 112122, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37632. -/
noncomputable def v37632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 30 ⟨7, 112122, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37633. -/
noncomputable def v37633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 31 ⟨7, 112122, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37634. -/
noncomputable def v37634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 32 ⟨7, 112122, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37635. -/
noncomputable def v37635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 33 ⟨7, 112122, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37636. -/
noncomputable def v37636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 34 ⟨7, 112122, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37637. -/
noncomputable def v37637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 35 ⟨7, 112122, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37638. -/
noncomputable def v37638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 36 ⟨7, 112122, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37639. -/
noncomputable def v37639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 37 ⟨7, 112122, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37640. -/
noncomputable def v37640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 38 ⟨7, 112122, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37641. -/
noncomputable def v37641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 39 ⟨7, 112122, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37642. -/
noncomputable def v37642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 40 ⟨7, 112122, 13, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37643. -/
noncomputable def v37643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 41 ⟨7, 112122, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37644. -/
noncomputable def v37644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112122 group7_112122_valid 42 ⟨7, 112122, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 112123. -/
noncomputable def group7Mask112123 : List PatternKey := [⟨7, 112123, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 112123, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112123, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112123, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112123, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112123, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112123, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112123, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112123, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112123, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112123, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112123, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112123, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112123, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112123, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112123, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112123, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112123, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112123, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112123, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112123, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112123, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112123, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112123, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112123, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112123, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_112123_valid : ∀ k ∈ group7Mask112123, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (112123 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 37645. -/
noncomputable def v37645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 0 ⟨7, 112123, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37646. -/
noncomputable def v37646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 1 ⟨7, 112123, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37647. -/
noncomputable def v37647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 2 ⟨7, 112123, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37648. -/
noncomputable def v37648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 3 ⟨7, 112123, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37649. -/
noncomputable def v37649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 4 ⟨7, 112123, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37650. -/
noncomputable def v37650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 5 ⟨7, 112123, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37651. -/
noncomputable def v37651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 6 ⟨7, 112123, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37652. -/
noncomputable def v37652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 7 ⟨7, 112123, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37653. -/
noncomputable def v37653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 8 ⟨7, 112123, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37654. -/
noncomputable def v37654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 9 ⟨7, 112123, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37655. -/
noncomputable def v37655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 10 ⟨7, 112123, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37656. -/
noncomputable def v37656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 11 ⟨7, 112123, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37657. -/
noncomputable def v37657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 12 ⟨7, 112123, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37658. -/
noncomputable def v37658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 13 ⟨7, 112123, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37659. -/
noncomputable def v37659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 14 ⟨7, 112123, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37660. -/
noncomputable def v37660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 15 ⟨7, 112123, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37661. -/
noncomputable def v37661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 16 ⟨7, 112123, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37662. -/
noncomputable def v37662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 17 ⟨7, 112123, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37663. -/
noncomputable def v37663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 18 ⟨7, 112123, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37664. -/
noncomputable def v37664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 19 ⟨7, 112123, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37665. -/
noncomputable def v37665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 20 ⟨7, 112123, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37666. -/
noncomputable def v37666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 21 ⟨7, 112123, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37667. -/
noncomputable def v37667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 22 ⟨7, 112123, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37668. -/
noncomputable def v37668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 23 ⟨7, 112123, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37669. -/
noncomputable def v37669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 24 ⟨7, 112123, 3, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37670. -/
noncomputable def v37670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 25 ⟨7, 112123, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37671. -/
noncomputable def v37671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 26 ⟨7, 112123, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37672. -/
noncomputable def v37672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 27 ⟨7, 112123, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37673. -/
noncomputable def v37673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 28 ⟨7, 112123, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37674. -/
noncomputable def v37674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 29 ⟨7, 112123, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37675. -/
noncomputable def v37675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 30 ⟨7, 112123, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37676. -/
noncomputable def v37676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 31 ⟨7, 112123, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37677. -/
noncomputable def v37677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 32 ⟨7, 112123, 4, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37678. -/
noncomputable def v37678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 33 ⟨7, 112123, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37679. -/
noncomputable def v37679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 34 ⟨7, 112123, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37680. -/
noncomputable def v37680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 35 ⟨7, 112123, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37681. -/
noncomputable def v37681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 36 ⟨7, 112123, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37682. -/
noncomputable def v37682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 37 ⟨7, 112123, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37683. -/
noncomputable def v37683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 38 ⟨7, 112123, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37684. -/
noncomputable def v37684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 39 ⟨7, 112123, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37685. -/
noncomputable def v37685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 40 ⟨7, 112123, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37686. -/
noncomputable def v37686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 41 ⟨7, 112123, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37687. -/
noncomputable def v37687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 42 ⟨7, 112123, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37688. -/
noncomputable def v37688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 43 ⟨7, 112123, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37689. -/
noncomputable def v37689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 44 ⟨7, 112123, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37690. -/
noncomputable def v37690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 45 ⟨7, 112123, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37691. -/
noncomputable def v37691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 46 ⟨7, 112123, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37692. -/
noncomputable def v37692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 47 ⟨7, 112123, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37693. -/
noncomputable def v37693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 48 ⟨7, 112123, 13, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37694. -/
noncomputable def v37694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 49 ⟨7, 112123, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37695. -/
noncomputable def v37695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112123 group7_112123_valid 50 ⟨7, 112123, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 112126. -/
noncomputable def group7Mask112126 : List PatternKey := [⟨7, 112126, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 112126, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112126, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112126, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112126, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112126, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112126, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112126, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112126, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112126, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112126, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112126, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112126, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112126, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112126, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112126, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112126, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112126, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112126, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112126, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112126, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112126, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112126, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112126, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112126, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112126, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    112126, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_112126_valid : ∀ k ∈ group7Mask112126, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (112126 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 37696. -/
noncomputable def v37696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 0 ⟨7, 112126, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37697. -/
noncomputable def v37697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 1 ⟨7, 112126, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37698. -/
noncomputable def v37698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 2 ⟨7, 112126, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37699. -/
noncomputable def v37699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 3 ⟨7, 112126, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37700. -/
noncomputable def v37700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 4 ⟨7, 112126, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37701. -/
noncomputable def v37701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 5 ⟨7, 112126, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37702. -/
noncomputable def v37702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 6 ⟨7, 112126, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37703. -/
noncomputable def v37703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 7 ⟨7, 112126, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37704. -/
noncomputable def v37704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 8 ⟨7, 112126, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37705. -/
noncomputable def v37705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 9 ⟨7, 112126, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37706. -/
noncomputable def v37706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 10 ⟨7, 112126, 1, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37707. -/
noncomputable def v37707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 11 ⟨7, 112126, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37708. -/
noncomputable def v37708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 12 ⟨7, 112126, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37709. -/
noncomputable def v37709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 13 ⟨7, 112126, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37710. -/
noncomputable def v37710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 14 ⟨7, 112126, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37711. -/
noncomputable def v37711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 15 ⟨7, 112126, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37712. -/
noncomputable def v37712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 16 ⟨7, 112126, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37713. -/
noncomputable def v37713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 17 ⟨7, 112126, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37714. -/
noncomputable def v37714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 18 ⟨7, 112126, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37715. -/
noncomputable def v37715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 19 ⟨7, 112126, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37716. -/
noncomputable def v37716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 20 ⟨7, 112126, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37717. -/
noncomputable def v37717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 21 ⟨7, 112126, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37718. -/
noncomputable def v37718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 22 ⟨7, 112126, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37719. -/
noncomputable def v37719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 23 ⟨7, 112126, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37720. -/
noncomputable def v37720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 24 ⟨7, 112126, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37721. -/
noncomputable def v37721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 25 ⟨7, 112126, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37722. -/
noncomputable def v37722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 26 ⟨7, 112126, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37723. -/
noncomputable def v37723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 27 ⟨7, 112126, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37724. -/
noncomputable def v37724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 28 ⟨7, 112126, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37725. -/
noncomputable def v37725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 29 ⟨7, 112126, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37726. -/
noncomputable def v37726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 30 ⟨7, 112126, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37727. -/
noncomputable def v37727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 31 ⟨7, 112126, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37728. -/
noncomputable def v37728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 32 ⟨7, 112126, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37729. -/
noncomputable def v37729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 33 ⟨7, 112126, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37730. -/
noncomputable def v37730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 34 ⟨7, 112126, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37731. -/
noncomputable def v37731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 35 ⟨7, 112126, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37732. -/
noncomputable def v37732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 36 ⟨7, 112126, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37733. -/
noncomputable def v37733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 37 ⟨7, 112126, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37734. -/
noncomputable def v37734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 38 ⟨7, 112126, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37735. -/
noncomputable def v37735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 39 ⟨7, 112126, 6, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37736. -/
noncomputable def v37736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 40 ⟨7, 112126, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37737. -/
noncomputable def v37737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 41 ⟨7, 112126, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37738. -/
noncomputable def v37738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 42 ⟨7, 112126, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37739. -/
noncomputable def v37739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 43 ⟨7, 112126, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37740. -/
noncomputable def v37740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 44 ⟨7, 112126, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37741. -/
noncomputable def v37741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 45 ⟨7, 112126, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37742. -/
noncomputable def v37742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 46 ⟨7, 112126, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37743. -/
noncomputable def v37743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 47 ⟨7, 112126, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37744. -/
noncomputable def v37744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 48 ⟨7, 112126, 10, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37745. -/
noncomputable def v37745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 49 ⟨7, 112126, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37746. -/
noncomputable def v37746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 50 ⟨7, 112126, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37747. -/
noncomputable def v37747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 51 ⟨7, 112126, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37748. -/
noncomputable def v37748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 52 ⟨7, 112126, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37749. -/
noncomputable def v37749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 53 ⟨7, 112126, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 37750. -/
noncomputable def v37750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask112126 group7_112126_valid 54 ⟨7, 112126, 13, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
end EN.Certificate.SharedKeys
