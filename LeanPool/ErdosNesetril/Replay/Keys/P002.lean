/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The verified pattern and serialization equality for canonical key entry 00113. -/
noncomputable def v00113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 0 ⟨4, 7, 0, 0, #[0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00114. -/
noncomputable def v00114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 1 ⟨4, 7, 0, 0, #[0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00115. -/
noncomputable def v00115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 2 ⟨4, 7, 0, 0, #[0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00116. -/
noncomputable def v00116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 3 ⟨4, 7, 0, 0, #[0, 0, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00117. -/
noncomputable def v00117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 4 ⟨4, 7, 0, 0, #[0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00118. -/
noncomputable def v00118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 5 ⟨4, 7, 0, 0, #[0, 0, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00119. -/
noncomputable def v00119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 6 ⟨4, 7, 0, 0, #[0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00120. -/
noncomputable def v00120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 7 ⟨4, 7, 0, 0, #[0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00121. -/
noncomputable def v00121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 8 ⟨4, 7, 0, 0, #[0, 1, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00122. -/
noncomputable def v00122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 9 ⟨4, 7, 0, 0, #[0, 1, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00123. -/
noncomputable def v00123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 10 ⟨4, 7, 0, 0, #[0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00124. -/
noncomputable def v00124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 11 ⟨4, 7, 0, 0, #[0, 2, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00125. -/
noncomputable def v00125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 12 ⟨4, 7, 0, 0, #[0, 3, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00126. -/
noncomputable def v00126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 13 ⟨4, 7, 0, 0, #[1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00127. -/
noncomputable def v00127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 14 ⟨4, 7, 0, 0, #[1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00128. -/
noncomputable def v00128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 15 ⟨4, 7, 0, 0, #[1, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00129. -/
noncomputable def v00129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 16 ⟨4, 7, 0, 0, #[1, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00130. -/
noncomputable def v00130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 17 ⟨4, 7, 0, 0, #[1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00131. -/
noncomputable def v00131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 18 ⟨4, 7, 0, 0, #[1, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00132. -/
noncomputable def v00132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 19 ⟨4, 7, 0, 0, #[1, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00133. -/
noncomputable def v00133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 20 ⟨4, 7, 0, 0, #[2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00134. -/
noncomputable def v00134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 21 ⟨4, 7, 0, 0, #[2, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00135. -/
noncomputable def v00135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 22 ⟨4, 7, 0, 0, #[2, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00136. -/
noncomputable def v00136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 23 ⟨4, 7, 0, 0, #[3, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00137. -/
noncomputable def v00137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 24 ⟨4, 7, 0, 1, #[0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00138. -/
noncomputable def v00138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 25 ⟨4, 7, 0, 1, #[0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00139. -/
noncomputable def v00139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 26 ⟨4, 7, 0, 1, #[0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00140. -/
noncomputable def v00140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 27 ⟨4, 7, 0, 1, #[0, 0, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00141. -/
noncomputable def v00141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 28 ⟨4, 7, 0, 1, #[0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00142. -/
noncomputable def v00142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 29 ⟨4, 7, 0, 1, #[0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00143. -/
noncomputable def v00143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 30 ⟨4, 7, 0, 1, #[0, 0, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00144. -/
noncomputable def v00144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 31 ⟨4, 7, 0, 1, #[0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00145. -/
noncomputable def v00145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 32 ⟨4, 7, 0, 1, #[0, 0, 2, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00146. -/
noncomputable def v00146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 33 ⟨4, 7, 0, 1, #[0, 0, 3, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00147. -/
noncomputable def v00147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 34 ⟨4, 7, 0, 1, #[0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00148. -/
noncomputable def v00148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 35 ⟨4, 7, 0, 1, #[0, 1, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00149. -/
noncomputable def v00149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 36 ⟨4, 7, 0, 1, #[0, 1, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00150. -/
noncomputable def v00150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 37 ⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00151. -/
noncomputable def v00151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 38 ⟨4, 7, 0, 1, #[1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00152. -/
noncomputable def v00152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 39 ⟨4, 7, 0, 1, #[1, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00153. -/
noncomputable def v00153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 40 ⟨4, 7, 0, 1, #[1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00154. -/
noncomputable def v00154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 41 ⟨4, 7, 0, 1, #[1, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00155. -/
noncomputable def v00155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 42 ⟨4, 7, 0, 1, #[1, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00156. -/
noncomputable def v00156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 43 ⟨4, 7, 0, 1, #[1, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00157. -/
noncomputable def v00157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 44 ⟨4, 7, 0, 1, #[2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00158. -/
noncomputable def v00158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 45 ⟨4, 7, 0, 1, #[2, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00159. -/
noncomputable def v00159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 46 ⟨4, 7, 0, 1, #[2, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00160. -/
noncomputable def v00160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys7
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid 47 ⟨4, 7, 0, 1, #[3, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00161. -/
noncomputable def v00161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 0 ⟨4, 13, 0, 0, #[0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00162. -/
noncomputable def v00162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 1 ⟨4, 13, 0, 0, #[0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00163. -/
noncomputable def v00163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 2 ⟨4, 13, 0, 0, #[0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00164. -/
noncomputable def v00164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 3 ⟨4, 13, 0, 0, #[0, 0, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00165. -/
noncomputable def v00165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 4 ⟨4, 13, 0, 0, #[0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00166. -/
noncomputable def v00166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 5 ⟨4, 13, 0, 0, #[0, 0, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00167. -/
noncomputable def v00167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 6 ⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00168. -/
noncomputable def v00168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 7 ⟨4, 13, 0, 0, #[0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00169. -/
noncomputable def v00169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 8 ⟨4, 13, 0, 0, #[0, 1, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00170. -/
noncomputable def v00170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 9 ⟨4, 13, 0, 0, #[0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00171. -/
noncomputable def v00171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 10 ⟨4, 13, 0, 0, #[0, 1, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00172. -/
noncomputable def v00172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 11 ⟨4, 13, 0, 0, #[0, 1, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00173. -/
noncomputable def v00173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 12 ⟨4, 13, 0, 0, #[0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00174. -/
noncomputable def v00174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 13 ⟨4, 13, 0, 0, #[0, 2, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00175. -/
noncomputable def v00175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 14 ⟨4, 13, 0, 0, #[0, 2, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00176. -/
noncomputable def v00176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 15 ⟨4, 13, 0, 0, #[0, 3, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00177. -/
noncomputable def v00177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 16 ⟨4, 13, 0, 0, #[1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00178. -/
noncomputable def v00178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 17 ⟨4, 13, 0, 0, #[1, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00179. -/
noncomputable def v00179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 18 ⟨4, 13, 0, 0, #[1, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00180. -/
noncomputable def v00180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 19 ⟨4, 13, 0, 2, #[0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00181. -/
noncomputable def v00181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 20 ⟨4, 13, 0, 2, #[0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00182. -/
noncomputable def v00182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 21 ⟨4, 13, 0, 2, #[0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00183. -/
noncomputable def v00183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 22 ⟨4, 13, 0, 2, #[0, 0, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00184. -/
noncomputable def v00184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 23 ⟨4, 13, 0, 2, #[0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00185. -/
noncomputable def v00185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 24 ⟨4, 13, 0, 2, #[0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00186. -/
noncomputable def v00186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 25 ⟨4, 13, 0, 2, #[0, 0, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00187. -/
noncomputable def v00187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 26 ⟨4, 13, 0, 2, #[0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00188. -/
noncomputable def v00188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 27 ⟨4, 13, 0, 2, #[0, 0, 2, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00189. -/
noncomputable def v00189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 28 ⟨4, 13, 0, 2, #[0, 0, 3, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00190. -/
noncomputable def v00190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 29 ⟨4, 13, 0, 2, #[0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00191. -/
noncomputable def v00191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 30 ⟨4, 13, 0, 2, #[0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00192. -/
noncomputable def v00192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 31 ⟨4, 13, 0, 2, #[0, 1, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00193. -/
noncomputable def v00193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 32 ⟨4, 13, 0, 2, #[0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00194. -/
noncomputable def v00194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 33 ⟨4, 13, 0, 2, #[0, 1, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00195. -/
noncomputable def v00195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 34 ⟨4, 13, 0, 2, #[0, 1, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00196. -/
noncomputable def v00196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 35 ⟨4, 13, 0, 2, #[0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00197. -/
noncomputable def v00197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 36 ⟨4, 13, 0, 2, #[0, 2, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00198. -/
noncomputable def v00198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 37 ⟨4, 13, 0, 2, #[0, 2, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00199. -/
noncomputable def v00199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 38 ⟨4, 13, 0, 2, #[0, 3, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00200. -/
noncomputable def v00200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 39 ⟨4, 13, 0, 2, #[1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00201. -/
noncomputable def v00201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 40 ⟨4, 13, 0, 2, #[1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00202. -/
noncomputable def v00202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 41 ⟨4, 13, 0, 2, #[1, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00203. -/
noncomputable def v00203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 42 ⟨4, 13, 0, 2, #[1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00204. -/
noncomputable def v00204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 43 ⟨4, 13, 0, 2, #[1, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00205. -/
noncomputable def v00205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 44 ⟨4, 13, 0, 2, #[1, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00206. -/
noncomputable def v00206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 45 ⟨4, 13, 0, 2, #[1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00207. -/
noncomputable def v00207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 46 ⟨4, 13, 0, 2, #[1, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00208. -/
noncomputable def v00208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 47 ⟨4, 13, 0, 2, #[1, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00209. -/
noncomputable def v00209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 48 ⟨4, 13, 0, 2, #[1, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00210. -/
noncomputable def v00210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 49 ⟨4, 13, 0, 2, #[2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00211. -/
noncomputable def v00211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 50 ⟨4, 13, 0, 2, #[2, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00212. -/
noncomputable def v00212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 51 ⟨4, 13, 0, 2, #[2, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00213. -/
noncomputable def v00213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 52 ⟨4, 13, 0, 2, #[2, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00214. -/
noncomputable def v00214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 53 ⟨4, 13, 0, 2, #[3, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00215. -/
noncomputable def v00215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 54 ⟨4, 13, 2, 2, #[0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00216. -/
noncomputable def v00216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 55 ⟨4, 13, 2, 2, #[0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00217. -/
noncomputable def v00217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 56 ⟨4, 13, 2, 2, #[0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00218. -/
noncomputable def v00218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 57 ⟨4, 13, 2, 2, #[0, 0, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00219. -/
noncomputable def v00219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 58 ⟨4, 13, 2, 2, #[0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00220. -/
noncomputable def v00220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 59 ⟨4, 13, 2, 2, #[0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00221. -/
noncomputable def v00221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 60 ⟨4, 13, 2, 2, #[0, 0, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00222. -/
noncomputable def v00222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 61 ⟨4, 13, 2, 2, #[0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00223. -/
noncomputable def v00223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 62 ⟨4, 13, 2, 2, #[0, 0, 2, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00224. -/
noncomputable def v00224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 63 ⟨4, 13, 2, 2, #[0, 0, 3, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00225. -/
noncomputable def v00225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 64 ⟨4, 13, 2, 2, #[0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00226. -/
noncomputable def v00226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 65 ⟨4, 13, 2, 2, #[0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00227. -/
noncomputable def v00227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 66 ⟨4, 13, 2, 2, #[0, 1, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00228. -/
noncomputable def v00228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 67 ⟨4, 13, 2, 2, #[0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00229. -/
noncomputable def v00229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 68 ⟨4, 13, 2, 2, #[0, 1, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00230. -/
noncomputable def v00230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 69 ⟨4, 13, 2, 2, #[0, 1, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00231. -/
noncomputable def v00231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 70 ⟨4, 13, 2, 2, #[0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00232. -/
noncomputable def v00232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 71 ⟨4, 13, 2, 2, #[0, 2, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00233. -/
noncomputable def v00233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 72 ⟨4, 13, 2, 2, #[0, 2, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00234. -/
noncomputable def v00234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 73 ⟨4, 13, 2, 2, #[0, 3, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00235. -/
noncomputable def v00235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 74 ⟨4, 13, 2, 2, #[1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00236. -/
noncomputable def v00236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 75 ⟨4, 13, 2, 2, #[1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00237. -/
noncomputable def v00237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 76 ⟨4, 13, 2, 2, #[1, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00238. -/
noncomputable def v00238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 77 ⟨4, 13, 2, 2, #[1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00239. -/
noncomputable def v00239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 78 ⟨4, 13, 2, 2, #[1, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00240. -/
noncomputable def v00240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 79 ⟨4, 13, 2, 2, #[1, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00241. -/
noncomputable def v00241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 80 ⟨4, 13, 2, 2, #[1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00242. -/
noncomputable def v00242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 81 ⟨4, 13, 2, 2, #[1, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00243. -/
noncomputable def v00243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 82 ⟨4, 13, 2, 2, #[1, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00244. -/
noncomputable def v00244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 83 ⟨4, 13, 2, 2, #[1, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00245. -/
noncomputable def v00245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 84 ⟨4, 13, 2, 2, #[2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00246. -/
noncomputable def v00246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 85 ⟨4, 13, 2, 2, #[2, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00247. -/
noncomputable def v00247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 86 ⟨4, 13, 2, 2, #[2, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00248. -/
noncomputable def v00248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 87 ⟨4, 13, 2, 2, #[2, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00249. -/
noncomputable def v00249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 88 ⟨4, 13, 2, 2, #[3, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00250. -/
noncomputable def v00250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 89 ⟨4, 13, 2, 3, #[0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00251. -/
noncomputable def v00251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 90 ⟨4, 13, 2, 3, #[0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00252. -/
noncomputable def v00252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 91 ⟨4, 13, 2, 3, #[0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00253. -/
noncomputable def v00253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 92 ⟨4, 13, 2, 3, #[0, 0, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00254. -/
noncomputable def v00254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 93 ⟨4, 13, 2, 3, #[0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00255. -/
noncomputable def v00255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 94 ⟨4, 13, 2, 3, #[0, 0, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00256. -/
noncomputable def v00256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 95 ⟨4, 13, 2, 3, #[0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00257. -/
noncomputable def v00257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 96 ⟨4, 13, 2, 3, #[0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00258. -/
noncomputable def v00258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 97 ⟨4, 13, 2, 3, #[0, 1, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00259. -/
noncomputable def v00259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 98 ⟨4, 13, 2, 3, #[0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00260. -/
noncomputable def v00260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 99 ⟨4, 13, 2, 3, #[0, 1, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00261. -/
noncomputable def v00261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 100 ⟨4, 13, 2, 3, #[0, 1, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00262. -/
noncomputable def v00262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 101 ⟨4, 13, 2, 3, #[0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00263. -/
noncomputable def v00263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 102 ⟨4, 13, 2, 3, #[0, 2, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00264. -/
noncomputable def v00264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 103 ⟨4, 13, 2, 3, #[0, 2, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00265. -/
noncomputable def v00265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 104 ⟨4, 13, 2, 3, #[0, 3, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00266. -/
noncomputable def v00266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 105 ⟨4, 13, 2, 3, #[1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00267. -/
noncomputable def v00267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 106 ⟨4, 13, 2, 3, #[1, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00268. -/
noncomputable def v00268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys13
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid 107 ⟨4, 13, 2, 3, #[1, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00269. -/
noncomputable def v00269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 0 ⟨4, 15, 0, 0, #[0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00270. -/
noncomputable def v00270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 1 ⟨4, 15, 0, 0, #[0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00271. -/
noncomputable def v00271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 2 ⟨4, 15, 0, 0, #[0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00272. -/
noncomputable def v00272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 3 ⟨4, 15, 0, 0, #[0, 0, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00273. -/
noncomputable def v00273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 4 ⟨4, 15, 0, 0, #[0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00274. -/
noncomputable def v00274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 5 ⟨4, 15, 0, 0, #[0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00275. -/
noncomputable def v00275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 6 ⟨4, 15, 0, 0, #[0, 0, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00276. -/
noncomputable def v00276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 7 ⟨4, 15, 0, 0, #[0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00277. -/
noncomputable def v00277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 8 ⟨4, 15, 0, 0, #[0, 0, 2, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00278. -/
noncomputable def v00278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 9 ⟨4, 15, 0, 0, #[0, 0, 3, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00279. -/
noncomputable def v00279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 10 ⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00280. -/
noncomputable def v00280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 11 ⟨4, 15, 0, 0, #[0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00281. -/
noncomputable def v00281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 12 ⟨4, 15, 0, 0, #[0, 1, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00282. -/
noncomputable def v00282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 13 ⟨4, 15, 0, 0, #[0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00283. -/
noncomputable def v00283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 14 ⟨4, 15, 0, 0, #[0, 1, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00284. -/
noncomputable def v00284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 15 ⟨4, 15, 0, 0, #[0, 1, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00285. -/
noncomputable def v00285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 16 ⟨4, 15, 0, 0, #[0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00286. -/
noncomputable def v00286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 17 ⟨4, 15, 0, 0, #[0, 2, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00287. -/
noncomputable def v00287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 18 ⟨4, 15, 0, 0, #[0, 2, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00288. -/
noncomputable def v00288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 19 ⟨4, 15, 0, 0, #[0, 3, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00289. -/
noncomputable def v00289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 20 ⟨4, 15, 0, 0, #[1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00290. -/
noncomputable def v00290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 21 ⟨4, 15, 0, 0, #[1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00291. -/
noncomputable def v00291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 22 ⟨4, 15, 0, 0, #[1, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00292. -/
noncomputable def v00292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 23 ⟨4, 15, 0, 0, #[1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00293. -/
noncomputable def v00293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 24 ⟨4, 15, 0, 0, #[1, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00294. -/
noncomputable def v00294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 25 ⟨4, 15, 0, 0, #[1, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00295. -/
noncomputable def v00295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 26 ⟨4, 15, 0, 0, #[1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00296. -/
noncomputable def v00296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 27 ⟨4, 15, 0, 0, #[1, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00297. -/
noncomputable def v00297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 28 ⟨4, 15, 0, 0, #[1, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00298. -/
noncomputable def v00298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 29 ⟨4, 15, 0, 0, #[1, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00299. -/
noncomputable def v00299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 30 ⟨4, 15, 0, 0, #[2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00300. -/
noncomputable def v00300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 31 ⟨4, 15, 0, 0, #[2, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00301. -/
noncomputable def v00301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 32 ⟨4, 15, 0, 0, #[2, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00302. -/
noncomputable def v00302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 33 ⟨4, 15, 0, 0, #[2, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00303. -/
noncomputable def v00303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 34 ⟨4, 15, 0, 0, #[3, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00304. -/
noncomputable def v00304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 35 ⟨4, 15, 0, 1, #[0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00305. -/
noncomputable def v00305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 36 ⟨4, 15, 0, 1, #[0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00306. -/
noncomputable def v00306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 37 ⟨4, 15, 0, 1, #[0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00307. -/
noncomputable def v00307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 38 ⟨4, 15, 0, 1, #[0, 0, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00308. -/
noncomputable def v00308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 39 ⟨4, 15, 0, 1, #[0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00309. -/
noncomputable def v00309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 40 ⟨4, 15, 0, 1, #[0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00310. -/
noncomputable def v00310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 41 ⟨4, 15, 0, 1, #[0, 0, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00311. -/
noncomputable def v00311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 42 ⟨4, 15, 0, 1, #[0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00312. -/
noncomputable def v00312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 43 ⟨4, 15, 0, 1, #[0, 0, 2, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00313. -/
noncomputable def v00313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 44 ⟨4, 15, 0, 1, #[0, 0, 3, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00314. -/
noncomputable def v00314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 45 ⟨4, 15, 0, 1, #[0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00315. -/
noncomputable def v00315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 46 ⟨4, 15, 0, 1, #[0, 1, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00316. -/
noncomputable def v00316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 47 ⟨4, 15, 0, 1, #[0, 1, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00317. -/
noncomputable def v00317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 48 ⟨4, 15, 0, 1, #[1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00318. -/
noncomputable def v00318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 49 ⟨4, 15, 0, 1, #[1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00319. -/
noncomputable def v00319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 50 ⟨4, 15, 0, 1, #[1, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00320. -/
noncomputable def v00320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 51 ⟨4, 15, 0, 1, #[1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00321. -/
noncomputable def v00321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 52 ⟨4, 15, 0, 1, #[1, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00322. -/
noncomputable def v00322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 53 ⟨4, 15, 0, 1, #[1, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00323. -/
noncomputable def v00323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 54 ⟨4, 15, 0, 1, #[1, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00324. -/
noncomputable def v00324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 55 ⟨4, 15, 0, 1, #[2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00325. -/
noncomputable def v00325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 56 ⟨4, 15, 0, 1, #[2, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00326. -/
noncomputable def v00326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 57 ⟨4, 15, 0, 1, #[2, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00327. -/
noncomputable def v00327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 58 ⟨4, 15, 0, 1, #[3, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00328. -/
noncomputable def v00328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 59 ⟨4, 15, 0, 2, #[0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00329. -/
noncomputable def v00329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 60 ⟨4, 15, 0, 2, #[0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00330. -/
noncomputable def v00330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 61 ⟨4, 15, 0, 2, #[0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00331. -/
noncomputable def v00331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 62 ⟨4, 15, 0, 2, #[0, 0, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00332. -/
noncomputable def v00332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 63 ⟨4, 15, 0, 2, #[0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00333. -/
noncomputable def v00333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 64 ⟨4, 15, 0, 2, #[0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00334. -/
noncomputable def v00334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 65 ⟨4, 15, 0, 2, #[0, 0, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00335. -/
noncomputable def v00335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 66 ⟨4, 15, 0, 2, #[0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00336. -/
noncomputable def v00336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 67 ⟨4, 15, 0, 2, #[0, 0, 2, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00337. -/
noncomputable def v00337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 68 ⟨4, 15, 0, 2, #[0, 0, 3, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00338. -/
noncomputable def v00338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 69 ⟨4, 15, 0, 2, #[0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00339. -/
noncomputable def v00339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 70 ⟨4, 15, 0, 2, #[0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00340. -/
noncomputable def v00340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 71 ⟨4, 15, 0, 2, #[0, 1, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00341. -/
noncomputable def v00341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 72 ⟨4, 15, 0, 2, #[0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00342. -/
noncomputable def v00342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 73 ⟨4, 15, 0, 2, #[0, 1, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00343. -/
noncomputable def v00343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 74 ⟨4, 15, 0, 2, #[0, 1, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00344. -/
noncomputable def v00344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 75 ⟨4, 15, 0, 2, #[0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00345. -/
noncomputable def v00345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 76 ⟨4, 15, 0, 2, #[0, 2, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00346. -/
noncomputable def v00346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 77 ⟨4, 15, 0, 2, #[0, 2, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00347. -/
noncomputable def v00347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 78 ⟨4, 15, 0, 2, #[0, 3, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00348. -/
noncomputable def v00348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 79 ⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00349. -/
noncomputable def v00349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 80 ⟨4, 15, 0, 2, #[1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00350. -/
noncomputable def v00350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 81 ⟨4, 15, 0, 2, #[1, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00351. -/
noncomputable def v00351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 82 ⟨4, 15, 0, 2, #[1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00352. -/
noncomputable def v00352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 83 ⟨4, 15, 0, 2, #[1, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00353. -/
noncomputable def v00353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 84 ⟨4, 15, 0, 2, #[1, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00354. -/
noncomputable def v00354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 85 ⟨4, 15, 0, 2, #[1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00355. -/
noncomputable def v00355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 86 ⟨4, 15, 0, 2, #[1, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00356. -/
noncomputable def v00356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 87 ⟨4, 15, 0, 2, #[1, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00357. -/
noncomputable def v00357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 88 ⟨4, 15, 0, 2, #[1, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00358. -/
noncomputable def v00358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 89 ⟨4, 15, 0, 2, #[2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00359. -/
noncomputable def v00359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 90 ⟨4, 15, 0, 2, #[2, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00360. -/
noncomputable def v00360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 91 ⟨4, 15, 0, 2, #[2, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00361. -/
noncomputable def v00361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 92 ⟨4, 15, 0, 2, #[2, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00362. -/
noncomputable def v00362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 93 ⟨4, 15, 0, 2, #[3, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00363. -/
noncomputable def v00363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 94 ⟨4, 15, 0, 3, #[0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00364. -/
noncomputable def v00364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 95 ⟨4, 15, 0, 3, #[0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00365. -/
noncomputable def v00365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 96 ⟨4, 15, 0, 3, #[0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00366. -/
noncomputable def v00366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 97 ⟨4, 15, 0, 3, #[0, 0, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00367. -/
noncomputable def v00367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 98 ⟨4, 15, 0, 3, #[0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00368. -/
noncomputable def v00368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 99 ⟨4, 15, 0, 3, #[0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00369. -/
noncomputable def v00369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 100 ⟨4, 15, 0, 3, #[0, 0, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00370. -/
noncomputable def v00370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 101 ⟨4, 15, 0, 3, #[0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00371. -/
noncomputable def v00371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 102 ⟨4, 15, 0, 3, #[0, 0, 2, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00372. -/
noncomputable def v00372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 103 ⟨4, 15, 0, 3, #[0, 0, 3, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00373. -/
noncomputable def v00373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 104 ⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00374. -/
noncomputable def v00374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 105 ⟨4, 15, 0, 3, #[0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00375. -/
noncomputable def v00375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 106 ⟨4, 15, 0, 3, #[0, 1, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00376. -/
noncomputable def v00376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 107 ⟨4, 15, 0, 3, #[0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00377. -/
noncomputable def v00377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 108 ⟨4, 15, 0, 3, #[0, 1, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00378. -/
noncomputable def v00378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 109 ⟨4, 15, 0, 3, #[0, 1, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00379. -/
noncomputable def v00379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 110 ⟨4, 15, 0, 3, #[0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00380. -/
noncomputable def v00380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 111 ⟨4, 15, 0, 3, #[0, 2, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00381. -/
noncomputable def v00381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 112 ⟨4, 15, 0, 3, #[0, 2, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00382. -/
noncomputable def v00382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 113 ⟨4, 15, 0, 3, #[0, 3, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00383. -/
noncomputable def v00383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 114 ⟨4, 15, 0, 3, #[1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00384. -/
noncomputable def v00384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 115 ⟨4, 15, 0, 3, #[1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00385. -/
noncomputable def v00385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 116 ⟨4, 15, 0, 3, #[1, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00386. -/
noncomputable def v00386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 117 ⟨4, 15, 0, 3, #[1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00387. -/
noncomputable def v00387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 118 ⟨4, 15, 0, 3, #[1, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00388. -/
noncomputable def v00388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 119 ⟨4, 15, 0, 3, #[1, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00389. -/
noncomputable def v00389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 120 ⟨4, 15, 0, 3, #[1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00390. -/
noncomputable def v00390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 121 ⟨4, 15, 0, 3, #[1, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00391. -/
noncomputable def v00391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 122 ⟨4, 15, 0, 3, #[1, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00392. -/
noncomputable def v00392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 123 ⟨4, 15, 0, 3, #[1, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00393. -/
noncomputable def v00393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 124 ⟨4, 15, 0, 3, #[2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00394. -/
noncomputable def v00394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 125 ⟨4, 15, 0, 3, #[2, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00395. -/
noncomputable def v00395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 126 ⟨4, 15, 0, 3, #[2, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00396. -/
noncomputable def v00396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 127 ⟨4, 15, 0, 3, #[2, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00397. -/
noncomputable def v00397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 128 ⟨4, 15, 0, 3, #[3, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00398. -/
noncomputable def v00398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 129 ⟨4, 15, 2, 2, #[0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00399. -/
noncomputable def v00399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 130 ⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00400. -/
noncomputable def v00400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 131 ⟨4, 15, 2, 2, #[0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00401. -/
noncomputable def v00401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 132 ⟨4, 15, 2, 2, #[0, 0, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00402. -/
noncomputable def v00402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 133 ⟨4, 15, 2, 2, #[0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00403. -/
noncomputable def v00403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 134 ⟨4, 15, 2, 2, #[0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00404. -/
noncomputable def v00404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 135 ⟨4, 15, 2, 2, #[0, 0, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00405. -/
noncomputable def v00405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 136 ⟨4, 15, 2, 2, #[0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00406. -/
noncomputable def v00406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 137 ⟨4, 15, 2, 2, #[0, 0, 2, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00407. -/
noncomputable def v00407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 138 ⟨4, 15, 2, 2, #[0, 0, 3, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00408. -/
noncomputable def v00408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 139 ⟨4, 15, 2, 2, #[0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00409. -/
noncomputable def v00409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 140 ⟨4, 15, 2, 2, #[0, 1, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00410. -/
noncomputable def v00410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 141 ⟨4, 15, 2, 2, #[0, 1, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00411. -/
noncomputable def v00411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 142 ⟨4, 15, 2, 2, #[1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00412. -/
noncomputable def v00412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 143 ⟨4, 15, 2, 2, #[1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00413. -/
noncomputable def v00413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 144 ⟨4, 15, 2, 2, #[1, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00414. -/
noncomputable def v00414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 145 ⟨4, 15, 2, 2, #[1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00415. -/
noncomputable def v00415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 146 ⟨4, 15, 2, 2, #[1, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00416. -/
noncomputable def v00416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 147 ⟨4, 15, 2, 2, #[1, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00417. -/
noncomputable def v00417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 148 ⟨4, 15, 2, 2, #[1, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00418. -/
noncomputable def v00418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 149 ⟨4, 15, 2, 2, #[2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00419. -/
noncomputable def v00419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 150 ⟨4, 15, 2, 2, #[2, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00420. -/
noncomputable def v00420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 151 ⟨4, 15, 2, 2, #[2, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00421. -/
noncomputable def v00421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 152 ⟨4, 15, 2, 2, #[3, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00422. -/
noncomputable def v00422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 153 ⟨4, 15, 2, 3, #[0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00423. -/
noncomputable def v00423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 154 ⟨4, 15, 2, 3, #[0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00424. -/
noncomputable def v00424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 155 ⟨4, 15, 2, 3, #[0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00425. -/
noncomputable def v00425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 156 ⟨4, 15, 2, 3, #[0, 0, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00426. -/
noncomputable def v00426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 157 ⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00427. -/
noncomputable def v00427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 158 ⟨4, 15, 2, 3, #[0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00428. -/
noncomputable def v00428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 159 ⟨4, 15, 2, 3, #[0, 0, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00429. -/
noncomputable def v00429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 160 ⟨4, 15, 2, 3, #[0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00430. -/
noncomputable def v00430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 161 ⟨4, 15, 2, 3, #[0, 0, 2, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00431. -/
noncomputable def v00431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 162 ⟨4, 15, 2, 3, #[0, 0, 3, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00432. -/
noncomputable def v00432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 163 ⟨4, 15, 2, 3, #[0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00433. -/
noncomputable def v00433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 164 ⟨4, 15, 2, 3, #[0, 1, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00434. -/
noncomputable def v00434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 165 ⟨4, 15, 2, 3, #[0, 1, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00435. -/
noncomputable def v00435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 166 ⟨4, 15, 2, 3, #[1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00436. -/
noncomputable def v00436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 167 ⟨4, 15, 2, 3, #[1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00437. -/
noncomputable def v00437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 168 ⟨4, 15, 2, 3, #[1, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00438. -/
noncomputable def v00438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 169 ⟨4, 15, 2, 3, #[1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00439. -/
noncomputable def v00439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 170 ⟨4, 15, 2, 3, #[1, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00440. -/
noncomputable def v00440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 171 ⟨4, 15, 2, 3, #[1, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00441. -/
noncomputable def v00441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 172 ⟨4, 15, 2, 3, #[1, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00442. -/
noncomputable def v00442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 173 ⟨4, 15, 2, 3, #[2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00443. -/
noncomputable def v00443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 174 ⟨4, 15, 2, 3, #[2, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00444. -/
noncomputable def v00444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 175 ⟨4, 15, 2, 3, #[2, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00445. -/
noncomputable def v00445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 176 ⟨4, 15, 2, 3, #[3, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00446. -/
noncomputable def v00446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 177 ⟨4, 15, 3, 3, #[0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00447. -/
noncomputable def v00447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 178 ⟨4, 15, 3, 3, #[0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00448. -/
noncomputable def v00448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 179 ⟨4, 15, 3, 3, #[0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00449. -/
noncomputable def v00449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 180 ⟨4, 15, 3, 3, #[0, 0, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00450. -/
noncomputable def v00450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 181 ⟨4, 15, 3, 3, #[0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00451. -/
noncomputable def v00451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 182 ⟨4, 15, 3, 3, #[0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00452. -/
noncomputable def v00452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 183 ⟨4, 15, 3, 3, #[0, 0, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00453. -/
noncomputable def v00453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 184 ⟨4, 15, 3, 3, #[0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00454. -/
noncomputable def v00454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 185 ⟨4, 15, 3, 3, #[0, 0, 2, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00455. -/
noncomputable def v00455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 186 ⟨4, 15, 3, 3, #[0, 0, 3, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00456. -/
noncomputable def v00456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 187 ⟨4, 15, 3, 3, #[0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00457. -/
noncomputable def v00457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 188 ⟨4, 15, 3, 3, #[0, 1, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00458. -/
noncomputable def v00458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 189 ⟨4, 15, 3, 3, #[0, 1, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00459. -/
noncomputable def v00459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 190 ⟨4, 15, 3, 3, #[1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00460. -/
noncomputable def v00460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 191 ⟨4, 15, 3, 3, #[1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00461. -/
noncomputable def v00461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 192 ⟨4, 15, 3, 3, #[1, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00462. -/
noncomputable def v00462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 193 ⟨4, 15, 3, 3, #[1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00463. -/
noncomputable def v00463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 194 ⟨4, 15, 3, 3, #[1, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00464. -/
noncomputable def v00464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 195 ⟨4, 15, 3, 3, #[1, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00465. -/
noncomputable def v00465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 196 ⟨4, 15, 3, 3, #[1, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00466. -/
noncomputable def v00466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 197 ⟨4, 15, 3, 3, #[2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00467. -/
noncomputable def v00467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 198 ⟨4, 15, 3, 3, #[2, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00468. -/
noncomputable def v00468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 199 ⟨4, 15, 3, 3, #[2, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00469. -/
noncomputable def v00469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys15
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid 200 ⟨4, 15, 3, 3, #[3, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00470. -/
noncomputable def v00470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 0 ⟨4, 30, 1, 1, #[0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00471. -/
noncomputable def v00471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 1 ⟨4, 30, 1, 1, #[0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00472. -/
noncomputable def v00472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 2 ⟨4, 30, 1, 1, #[0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00473. -/
noncomputable def v00473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 3 ⟨4, 30, 1, 1, #[0, 0, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00474. -/
noncomputable def v00474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 4 ⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00475. -/
noncomputable def v00475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 5 ⟨4, 30, 1, 1, #[0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00476. -/
noncomputable def v00476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 6 ⟨4, 30, 1, 1, #[0, 0, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00477. -/
noncomputable def v00477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 7 ⟨4, 30, 1, 1, #[0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00478. -/
noncomputable def v00478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 8 ⟨4, 30, 1, 1, #[0, 0, 2, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00479. -/
noncomputable def v00479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 9 ⟨4, 30, 1, 1, #[0, 0, 3, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00480. -/
noncomputable def v00480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 10 ⟨4, 30, 1, 1, #[0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00481. -/
noncomputable def v00481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 11 ⟨4, 30, 1, 1, #[0, 1, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00482. -/
noncomputable def v00482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 12 ⟨4, 30, 1, 1, #[0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00483. -/
noncomputable def v00483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 13 ⟨4, 30, 1, 1, #[0, 1, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00484. -/
noncomputable def v00484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 14 ⟨4, 30, 1, 1, #[0, 1, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00485. -/
noncomputable def v00485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 15 ⟨4, 30, 1, 1, #[0, 2, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00486. -/
noncomputable def v00486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 16 ⟨4, 30, 1, 1, #[1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00487. -/
noncomputable def v00487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 17 ⟨4, 30, 1, 1, #[1, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00488. -/
noncomputable def v00488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 18 ⟨4, 30, 1, 1, #[1, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00489. -/
noncomputable def v00489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 19 ⟨4, 30, 1, 2, #[0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00490. -/
noncomputable def v00490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 20 ⟨4, 30, 1, 2, #[0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00491. -/
noncomputable def v00491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 21 ⟨4, 30, 1, 2, #[0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00492. -/
noncomputable def v00492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 22 ⟨4, 30, 1, 2, #[0, 0, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00493. -/
noncomputable def v00493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 23 ⟨4, 30, 1, 2, #[0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00494. -/
noncomputable def v00494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 24 ⟨4, 30, 1, 2, #[0, 0, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00495. -/
noncomputable def v00495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 25 ⟨4, 30, 1, 2, #[0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00496. -/
noncomputable def v00496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 26 ⟨4, 30, 1, 2, #[0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00497. -/
noncomputable def v00497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 27 ⟨4, 30, 1, 2, #[0, 1, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00498. -/
noncomputable def v00498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 28 ⟨4, 30, 1, 2, #[0, 1, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00499. -/
noncomputable def v00499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 29 ⟨4, 30, 1, 2, #[0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00500. -/
noncomputable def v00500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 30 ⟨4, 30, 1, 2, #[0, 2, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00501. -/
noncomputable def v00501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 31 ⟨4, 30, 1, 2, #[0, 3, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00502. -/
noncomputable def v00502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 32 ⟨4, 30, 1, 2, #[1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00503. -/
noncomputable def v00503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 33 ⟨4, 30, 1, 2, #[1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00504. -/
noncomputable def v00504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 34 ⟨4, 30, 1, 2, #[1, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00505. -/
noncomputable def v00505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 35 ⟨4, 30, 1, 2, #[1, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00506. -/
noncomputable def v00506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 36 ⟨4, 30, 1, 2, #[1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00507. -/
noncomputable def v00507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 37 ⟨4, 30, 1, 2, #[1, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00508. -/
noncomputable def v00508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 38 ⟨4, 30, 1, 2, #[1, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00509. -/
noncomputable def v00509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 39 ⟨4, 30, 1, 2, #[2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00510. -/
noncomputable def v00510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 40 ⟨4, 30, 1, 2, #[2, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00511. -/
noncomputable def v00511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 41 ⟨4, 30, 1, 2, #[2, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00512. -/
noncomputable def v00512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 42 ⟨4, 30, 1, 2, #[3, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00513. -/
noncomputable def v00513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 43 ⟨4, 30, 1, 4, #[0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00514. -/
noncomputable def v00514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 44 ⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00515. -/
noncomputable def v00515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 45 ⟨4, 30, 1, 4, #[0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00516. -/
noncomputable def v00516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 46 ⟨4, 30, 1, 4, #[0, 0, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00517. -/
noncomputable def v00517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 47 ⟨4, 30, 1, 4, #[0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00518. -/
noncomputable def v00518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 48 ⟨4, 30, 1, 4, #[0, 0, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00519. -/
noncomputable def v00519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 49 ⟨4, 30, 1, 4, #[0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00520. -/
noncomputable def v00520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 50 ⟨4, 30, 1, 4, #[0, 1, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00521. -/
noncomputable def v00521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 51 ⟨4, 30, 1, 4, #[0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00522. -/
noncomputable def v00522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 52 ⟨4, 30, 1, 4, #[0, 1, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00523. -/
noncomputable def v00523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys30
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid 53 ⟨4, 30, 1, 4, #[0, 1, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00524. -/
noncomputable def v00524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 0 ⟨4, 31, 0, 0, #[0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00525. -/
noncomputable def v00525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 1 ⟨4, 31, 0, 0, #[0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00526. -/
noncomputable def v00526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 2 ⟨4, 31, 0, 0, #[0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00527. -/
noncomputable def v00527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 3 ⟨4, 31, 0, 0, #[0, 0, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00528. -/
noncomputable def v00528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 4 ⟨4, 31, 0, 0, #[0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00529. -/
noncomputable def v00529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 5 ⟨4, 31, 0, 0, #[0, 0, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00530. -/
noncomputable def v00530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 6 ⟨4, 31, 0, 0, #[0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00531. -/
noncomputable def v00531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 7 ⟨4, 31, 0, 0, #[0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00532. -/
noncomputable def v00532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 8 ⟨4, 31, 0, 0, #[0, 1, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00533. -/
noncomputable def v00533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 9 ⟨4, 31, 0, 0, #[0, 1, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00534. -/
noncomputable def v00534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 10 ⟨4, 31, 0, 0, #[0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00535. -/
noncomputable def v00535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 11 ⟨4, 31, 0, 0, #[0, 2, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00536. -/
noncomputable def v00536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 12 ⟨4, 31, 0, 0, #[0, 3, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00537. -/
noncomputable def v00537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 13 ⟨4, 31, 0, 0, #[1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00538. -/
noncomputable def v00538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 14 ⟨4, 31, 0, 0, #[1, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00539. -/
noncomputable def v00539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 15 ⟨4, 31, 0, 0, #[1, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00540. -/
noncomputable def v00540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 16 ⟨4, 31, 0, 1, #[0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00541. -/
noncomputable def v00541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 17 ⟨4, 31, 0, 1, #[0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00542. -/
noncomputable def v00542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 18 ⟨4, 31, 0, 1, #[0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00543. -/
noncomputable def v00543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 19 ⟨4, 31, 0, 1, #[0, 0, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00544. -/
noncomputable def v00544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 20 ⟨4, 31, 0, 1, #[0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00545. -/
noncomputable def v00545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 21 ⟨4, 31, 0, 1, #[0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00546. -/
noncomputable def v00546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 22 ⟨4, 31, 0, 1, #[0, 0, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00547. -/
noncomputable def v00547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 23 ⟨4, 31, 0, 1, #[0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00548. -/
noncomputable def v00548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 24 ⟨4, 31, 0, 1, #[0, 0, 2, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00549. -/
noncomputable def v00549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 25 ⟨4, 31, 0, 1, #[0, 0, 3, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00550. -/
noncomputable def v00550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 26 ⟨4, 31, 0, 1, #[0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00551. -/
noncomputable def v00551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 27 ⟨4, 31, 0, 1, #[0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00552. -/
noncomputable def v00552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 28 ⟨4, 31, 0, 1, #[0, 1, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00553. -/
noncomputable def v00553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 29 ⟨4, 31, 0, 1, #[0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00554. -/
noncomputable def v00554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 30 ⟨4, 31, 0, 1, #[0, 1, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00555. -/
noncomputable def v00555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 31 ⟨4, 31, 0, 1, #[0, 1, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00556. -/
noncomputable def v00556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 32 ⟨4, 31, 0, 1, #[0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00557. -/
noncomputable def v00557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 33 ⟨4, 31, 0, 1, #[0, 2, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00558. -/
noncomputable def v00558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 34 ⟨4, 31, 0, 1, #[0, 2, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00559. -/
noncomputable def v00559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 35 ⟨4, 31, 0, 1, #[0, 3, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00560. -/
noncomputable def v00560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 36 ⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00561. -/
noncomputable def v00561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 37 ⟨4, 31, 0, 1, #[1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00562. -/
noncomputable def v00562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 38 ⟨4, 31, 0, 1, #[1, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00563. -/
noncomputable def v00563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 39 ⟨4, 31, 0, 1, #[1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00564. -/
noncomputable def v00564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 40 ⟨4, 31, 0, 1, #[1, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00565. -/
noncomputable def v00565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 41 ⟨4, 31, 0, 1, #[1, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00566. -/
noncomputable def v00566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 42 ⟨4, 31, 0, 1, #[1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00567. -/
noncomputable def v00567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 43 ⟨4, 31, 0, 1, #[1, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00568. -/
noncomputable def v00568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 44 ⟨4, 31, 0, 1, #[1, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00569. -/
noncomputable def v00569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 45 ⟨4, 31, 0, 1, #[1, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00570. -/
noncomputable def v00570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 46 ⟨4, 31, 0, 1, #[2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00571. -/
noncomputable def v00571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 47 ⟨4, 31, 0, 1, #[2, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00572. -/
noncomputable def v00572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 48 ⟨4, 31, 0, 1, #[2, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00573. -/
noncomputable def v00573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 49 ⟨4, 31, 0, 1, #[2, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00574. -/
noncomputable def v00574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 50 ⟨4, 31, 0, 1, #[3, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00575. -/
noncomputable def v00575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 51 ⟨4, 31, 1, 1, #[0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00576. -/
noncomputable def v00576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 52 ⟨4, 31, 1, 1, #[0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00577. -/
noncomputable def v00577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 53 ⟨4, 31, 1, 1, #[0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00578. -/
noncomputable def v00578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 54 ⟨4, 31, 1, 1, #[0, 0, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00579. -/
noncomputable def v00579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 55 ⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00580. -/
noncomputable def v00580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 56 ⟨4, 31, 1, 1, #[0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00581. -/
noncomputable def v00581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 57 ⟨4, 31, 1, 1, #[0, 0, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00582. -/
noncomputable def v00582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 58 ⟨4, 31, 1, 1, #[0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00583. -/
noncomputable def v00583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 59 ⟨4, 31, 1, 1, #[0, 0, 2, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00584. -/
noncomputable def v00584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 60 ⟨4, 31, 1, 1, #[0, 0, 3, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00585. -/
noncomputable def v00585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 61 ⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00586. -/
noncomputable def v00586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 62 ⟨4, 31, 1, 1, #[0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00587. -/
noncomputable def v00587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 63 ⟨4, 31, 1, 1, #[0, 1, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00588. -/
noncomputable def v00588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 64 ⟨4, 31, 1, 1, #[0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00589. -/
noncomputable def v00589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 65 ⟨4, 31, 1, 1, #[0, 1, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00590. -/
noncomputable def v00590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 66 ⟨4, 31, 1, 1, #[0, 1, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00591. -/
noncomputable def v00591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 67 ⟨4, 31, 1, 1, #[0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00592. -/
noncomputable def v00592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 68 ⟨4, 31, 1, 1, #[0, 2, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00593. -/
noncomputable def v00593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 69 ⟨4, 31, 1, 1, #[0, 2, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00594. -/
noncomputable def v00594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 70 ⟨4, 31, 1, 1, #[0, 3, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00595. -/
noncomputable def v00595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 71 ⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00596. -/
noncomputable def v00596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 72 ⟨4, 31, 1, 1, #[1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00597. -/
noncomputable def v00597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 73 ⟨4, 31, 1, 1, #[1, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00598. -/
noncomputable def v00598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 74 ⟨4, 31, 1, 1, #[1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00599. -/
noncomputable def v00599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 75 ⟨4, 31, 1, 1, #[1, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00600. -/
noncomputable def v00600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 76 ⟨4, 31, 1, 1, #[1, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00601. -/
noncomputable def v00601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 77 ⟨4, 31, 1, 1, #[1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00602. -/
noncomputable def v00602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 78 ⟨4, 31, 1, 1, #[1, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00603. -/
noncomputable def v00603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 79 ⟨4, 31, 1, 1, #[1, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00604. -/
noncomputable def v00604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 80 ⟨4, 31, 1, 1, #[1, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00605. -/
noncomputable def v00605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 81 ⟨4, 31, 1, 1, #[2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00606. -/
noncomputable def v00606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 82 ⟨4, 31, 1, 1, #[2, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00607. -/
noncomputable def v00607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 83 ⟨4, 31, 1, 1, #[2, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00608. -/
noncomputable def v00608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 84 ⟨4, 31, 1, 1, #[2, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00609. -/
noncomputable def v00609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 85 ⟨4, 31, 1, 1, #[3, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00610. -/
noncomputable def v00610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 86 ⟨4, 31, 1, 2, #[0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00611. -/
noncomputable def v00611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 87 ⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00612. -/
noncomputable def v00612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 88 ⟨4, 31, 1, 2, #[0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00613. -/
noncomputable def v00613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 89 ⟨4, 31, 1, 2, #[0, 0, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00614. -/
noncomputable def v00614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 90 ⟨4, 31, 1, 2, #[0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00615. -/
noncomputable def v00615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 91 ⟨4, 31, 1, 2, #[0, 0, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00616. -/
noncomputable def v00616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 92 ⟨4, 31, 1, 2, #[0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00617. -/
noncomputable def v00617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 93 ⟨4, 31, 1, 2, #[0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00618. -/
noncomputable def v00618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 94 ⟨4, 31, 1, 2, #[0, 1, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00619. -/
noncomputable def v00619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 95 ⟨4, 31, 1, 2, #[0, 1, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00620. -/
noncomputable def v00620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 96 ⟨4, 31, 1, 2, #[0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00621. -/
noncomputable def v00621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 97 ⟨4, 31, 1, 2, #[0, 2, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00622. -/
noncomputable def v00622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 98 ⟨4, 31, 1, 2, #[0, 3, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00623. -/
noncomputable def v00623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 99 ⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00624. -/
noncomputable def v00624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 100 ⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00625. -/
noncomputable def v00625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 101 ⟨4, 31, 1, 2, #[1, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00626. -/
noncomputable def v00626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 102 ⟨4, 31, 1, 2, #[1, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00627. -/
noncomputable def v00627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 103 ⟨4, 31, 1, 2, #[1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00628. -/
noncomputable def v00628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 104 ⟨4, 31, 1, 2, #[1, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00629. -/
noncomputable def v00629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 105 ⟨4, 31, 1, 2, #[1, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00630. -/
noncomputable def v00630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 106 ⟨4, 31, 1, 2, #[2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00631. -/
noncomputable def v00631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 107 ⟨4, 31, 1, 2, #[2, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00632. -/
noncomputable def v00632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 108 ⟨4, 31, 1, 2, #[2, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00633. -/
noncomputable def v00633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 109 ⟨4, 31, 1, 2, #[3, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00634. -/
noncomputable def v00634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 110 ⟨4, 31, 1, 3, #[0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00635. -/
noncomputable def v00635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 111 ⟨4, 31, 1, 3, #[0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00636. -/
noncomputable def v00636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 112 ⟨4, 31, 1, 3, #[0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00637. -/
noncomputable def v00637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 113 ⟨4, 31, 1, 3, #[0, 0, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00638. -/
noncomputable def v00638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 114 ⟨4, 31, 1, 3, #[0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00639. -/
noncomputable def v00639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 115 ⟨4, 31, 1, 3, #[0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00640. -/
noncomputable def v00640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 116 ⟨4, 31, 1, 3, #[0, 0, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00641. -/
noncomputable def v00641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 117 ⟨4, 31, 1, 3, #[0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00642. -/
noncomputable def v00642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 118 ⟨4, 31, 1, 3, #[0, 0, 2, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00643. -/
noncomputable def v00643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 119 ⟨4, 31, 1, 3, #[0, 0, 3, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00644. -/
noncomputable def v00644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 120 ⟨4, 31, 1, 3, #[0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00645. -/
noncomputable def v00645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 121 ⟨4, 31, 1, 3, #[0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00646. -/
noncomputable def v00646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 122 ⟨4, 31, 1, 3, #[0, 1, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00647. -/
noncomputable def v00647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 123 ⟨4, 31, 1, 3, #[0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00648. -/
noncomputable def v00648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 124 ⟨4, 31, 1, 3, #[0, 1, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00649. -/
noncomputable def v00649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 125 ⟨4, 31, 1, 3, #[0, 1, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00650. -/
noncomputable def v00650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 126 ⟨4, 31, 1, 3, #[0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00651. -/
noncomputable def v00651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 127 ⟨4, 31, 1, 3, #[0, 2, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00652. -/
noncomputable def v00652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 128 ⟨4, 31, 1, 3, #[0, 2, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00653. -/
noncomputable def v00653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 129 ⟨4, 31, 1, 3, #[0, 3, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00654. -/
noncomputable def v00654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 130 ⟨4, 31, 1, 3, #[1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00655. -/
noncomputable def v00655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 131 ⟨4, 31, 1, 3, #[1, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00656. -/
noncomputable def v00656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 132 ⟨4, 31, 1, 3, #[1, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00657. -/
noncomputable def v00657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 133 ⟨4, 31, 1, 3, #[1, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00658. -/
noncomputable def v00658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 134 ⟨4, 31, 1, 4, #[0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00659. -/
noncomputable def v00659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 135 ⟨4, 31, 1, 4, #[0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00660. -/
noncomputable def v00660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 136 ⟨4, 31, 1, 4, #[0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00661. -/
noncomputable def v00661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 137 ⟨4, 31, 1, 4, #[0, 0, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00662. -/
noncomputable def v00662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 138 ⟨4, 31, 1, 4, #[0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00663. -/
noncomputable def v00663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 139 ⟨4, 31, 1, 4, #[0, 0, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00664. -/
noncomputable def v00664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 140 ⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00665. -/
noncomputable def v00665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 141 ⟨4, 31, 1, 4, #[0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00666. -/
noncomputable def v00666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 142 ⟨4, 31, 1, 4, #[0, 1, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00667. -/
noncomputable def v00667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 143 ⟨4, 31, 1, 4, #[0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00668. -/
noncomputable def v00668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 144 ⟨4, 31, 1, 4, #[0, 1, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00669. -/
noncomputable def v00669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 145 ⟨4, 31, 1, 4, #[0, 1, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00670. -/
noncomputable def v00670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 146 ⟨4, 31, 1, 4, #[0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00671. -/
noncomputable def v00671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 147 ⟨4, 31, 1, 4, #[0, 2, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00672. -/
noncomputable def v00672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 148 ⟨4, 31, 1, 4, #[0, 2, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00673. -/
noncomputable def v00673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 149 ⟨4, 31, 1, 4, #[0, 3, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00674. -/
noncomputable def v00674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 150 ⟨4, 31, 1, 4, #[1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00675. -/
noncomputable def v00675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 151 ⟨4, 31, 1, 4, #[1, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00676. -/
noncomputable def v00676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys31
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid 152 ⟨4, 31, 1, 4, #[1, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00677. -/
noncomputable def v00677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 0 ⟨4, 63, 0, 0, #[0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00678. -/
noncomputable def v00678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 1 ⟨4, 63, 0, 0, #[0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00679. -/
noncomputable def v00679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 2 ⟨4, 63, 0, 0, #[0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00680. -/
noncomputable def v00680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 3 ⟨4, 63, 0, 0, #[0, 0, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00681. -/
noncomputable def v00681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 4 ⟨4, 63, 0, 0, #[0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00682. -/
noncomputable def v00682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 5 ⟨4, 63, 0, 0, #[0, 0, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00683. -/
noncomputable def v00683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 6 ⟨4, 63, 0, 0, #[0, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00684. -/
noncomputable def v00684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 7 ⟨4, 63, 0, 0, #[0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00685. -/
noncomputable def v00685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 8 ⟨4, 63, 0, 0, #[0, 1, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00686. -/
noncomputable def v00686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 9 ⟨4, 63, 0, 0, #[0, 1, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00687. -/
noncomputable def v00687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 10 ⟨4, 63, 0, 0, #[0, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00688. -/
noncomputable def v00688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 11 ⟨4, 63, 0, 0, #[0, 2, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00689. -/
noncomputable def v00689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 12 ⟨4, 63, 0, 0, #[0, 3, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00690. -/
noncomputable def v00690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 13 ⟨4, 63, 0, 0, #[1, 1, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00691. -/
noncomputable def v00691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 14 ⟨4, 63, 0, 0, #[1, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00692. -/
noncomputable def v00692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 15 ⟨4, 63, 0, 0, #[1, 2, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00693. -/
noncomputable def v00693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 16 ⟨4, 63, 0, 1, #[0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00694. -/
noncomputable def v00694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 17 ⟨4, 63, 0, 1, #[0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00695. -/
noncomputable def v00695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 18 ⟨4, 63, 0, 1, #[0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00696. -/
noncomputable def v00696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 19 ⟨4, 63, 0, 1, #[0, 0, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00697. -/
noncomputable def v00697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 20 ⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00698. -/
noncomputable def v00698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 21 ⟨4, 63, 0, 1, #[0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00699. -/
noncomputable def v00699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 22 ⟨4, 63, 0, 1, #[0, 0, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00700. -/
noncomputable def v00700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 23 ⟨4, 63, 0, 1, #[0, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00701. -/
noncomputable def v00701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 24 ⟨4, 63, 0, 1, #[0, 0, 2, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00702. -/
noncomputable def v00702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 25 ⟨4, 63, 0, 1, #[0, 0, 3, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00703. -/
noncomputable def v00703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 26 ⟨4, 63, 0, 1, #[0, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00704. -/
noncomputable def v00704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 27 ⟨4, 63, 0, 1, #[0, 1, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00705. -/
noncomputable def v00705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 28 ⟨4, 63, 0, 1, #[0, 1, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00706. -/
noncomputable def v00706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 29 ⟨4, 63, 0, 1, #[1, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00707. -/
noncomputable def v00707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 30 ⟨4, 63, 0, 1, #[1, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00708. -/
noncomputable def v00708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 31 ⟨4, 63, 0, 1, #[1, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00709. -/
noncomputable def v00709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 32 ⟨4, 63, 0, 1, #[1, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00710. -/
noncomputable def v00710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 33 ⟨4, 63, 0, 1, #[1, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00711. -/
noncomputable def v00711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 34 ⟨4, 63, 0, 1, #[1, 0, 2, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00712. -/
noncomputable def v00712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 35 ⟨4, 63, 0, 1, #[1, 1, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00713. -/
noncomputable def v00713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 36 ⟨4, 63, 0, 1, #[2, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00714. -/
noncomputable def v00714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 37 ⟨4, 63, 0, 1, #[2, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00715. -/
noncomputable def v00715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 38 ⟨4, 63, 0, 1, #[2, 0, 1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00716. -/
noncomputable def v00716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 39 ⟨4, 63, 0, 1, #[3, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00717. -/
noncomputable def v00717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 40 ⟨4, 63, 0, 5, #[0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00718. -/
noncomputable def v00718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 41 ⟨4, 63, 0, 5, #[0, 0, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00719. -/
noncomputable def v00719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 42 ⟨4, 63, 0, 5, #[0, 0, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00720. -/
noncomputable def v00720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 43 ⟨4, 63, 0, 5, #[0, 0, 0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00721. -/
noncomputable def v00721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 44 ⟨4, 63, 0, 5, #[0, 0, 1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00722. -/
noncomputable def v00722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 45 ⟨4, 63, 0, 5, #[0, 0, 1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00723. -/
noncomputable def v00723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 46 ⟨4, 63, 0, 5, #[0, 1, 0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00724. -/
noncomputable def v00724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 47 ⟨4, 63, 0, 5, #[0, 1, 0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00725. -/
noncomputable def v00725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size4.keys63
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid 48 ⟨4, 63, 0, 5, #[0, 1, 1, 1]⟩ rfl
end EN.Certificate.SharedKeys
