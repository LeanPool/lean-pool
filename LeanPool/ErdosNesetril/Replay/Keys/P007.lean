/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The verified pattern and serialization equality for canonical key entry 03089. -/
noncomputable def v03089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 0 ⟨5, 254, 1, 1, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03090. -/
noncomputable def v03090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 1 ⟨5, 254, 1, 1, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03091. -/
noncomputable def v03091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 2 ⟨5, 254, 1, 1, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03092. -/
noncomputable def v03092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 3 ⟨5, 254, 1, 1, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03093. -/
noncomputable def v03093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 4 ⟨5, 254, 1, 1, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03094. -/
noncomputable def v03094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 5 ⟨5, 254, 1, 1, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03095. -/
noncomputable def v03095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 6 ⟨5, 254, 1, 1, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03096. -/
noncomputable def v03096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 7 ⟨5, 254, 1, 1, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03097. -/
noncomputable def v03097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 8 ⟨5, 254, 1, 1, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03098. -/
noncomputable def v03098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 9 ⟨5, 254, 1, 1, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03099. -/
noncomputable def v03099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 10 ⟨5, 254, 1, 1, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03100. -/
noncomputable def v03100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 11 ⟨5, 254, 1, 1, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03101. -/
noncomputable def v03101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 12 ⟨5, 254, 1, 1, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03102. -/
noncomputable def v03102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 13 ⟨5, 254, 1, 1, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03103. -/
noncomputable def v03103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 14 ⟨5, 254, 1, 1, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03104. -/
noncomputable def v03104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 15 ⟨5, 254, 1, 1, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03105. -/
noncomputable def v03105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 16 ⟨5, 254, 1, 1, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03106. -/
noncomputable def v03106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 17 ⟨5, 254, 1, 1, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03107. -/
noncomputable def v03107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 18 ⟨5, 254, 1, 1, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03108. -/
noncomputable def v03108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 19 ⟨5, 254, 1, 1, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03109. -/
noncomputable def v03109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 20 ⟨5, 254, 1, 1, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03110. -/
noncomputable def v03110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 21 ⟨5, 254, 1, 2, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03111. -/
noncomputable def v03111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 22 ⟨5, 254, 1, 2, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03112. -/
noncomputable def v03112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 23 ⟨5, 254, 1, 2, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03113. -/
noncomputable def v03113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 24 ⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03114. -/
noncomputable def v03114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 25 ⟨5, 254, 1, 2, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03115. -/
noncomputable def v03115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 26 ⟨5, 254, 1, 2, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03116. -/
noncomputable def v03116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 27 ⟨5, 254, 1, 2, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03117. -/
noncomputable def v03117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 28 ⟨5, 254, 1, 2, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03118. -/
noncomputable def v03118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 29 ⟨5, 254, 1, 2, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03119. -/
noncomputable def v03119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 30 ⟨5, 254, 1, 2, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03120. -/
noncomputable def v03120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 31 ⟨5, 254, 1, 2, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03121. -/
noncomputable def v03121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 32 ⟨5, 254, 1, 2, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03122. -/
noncomputable def v03122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 33 ⟨5, 254, 1, 2, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03123. -/
noncomputable def v03123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 34 ⟨5, 254, 1, 2, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03124. -/
noncomputable def v03124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 35 ⟨5, 254, 1, 2, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03125. -/
noncomputable def v03125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 36 ⟨5, 254, 1, 2, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03126. -/
noncomputable def v03126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 37 ⟨5, 254, 1, 3, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03127. -/
noncomputable def v03127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 38 ⟨5, 254, 1, 3, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03128. -/
noncomputable def v03128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 39 ⟨5, 254, 1, 3, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03129. -/
noncomputable def v03129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 40 ⟨5, 254, 1, 3, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03130. -/
noncomputable def v03130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 41 ⟨5, 254, 1, 3, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03131. -/
noncomputable def v03131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 42 ⟨5, 254, 1, 3, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03132. -/
noncomputable def v03132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 43 ⟨5, 254, 1, 3, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03133. -/
noncomputable def v03133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 44 ⟨5, 254, 1, 3, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03134. -/
noncomputable def v03134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 45 ⟨5, 254, 1, 3, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03135. -/
noncomputable def v03135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 46 ⟨5, 254, 1, 3, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03136. -/
noncomputable def v03136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 47 ⟨5, 254, 1, 3, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03137. -/
noncomputable def v03137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 48 ⟨5, 254, 1, 3, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03138. -/
noncomputable def v03138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 49 ⟨5, 254, 1, 3, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03139. -/
noncomputable def v03139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 50 ⟨5, 254, 1, 3, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03140. -/
noncomputable def v03140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 51 ⟨5, 254, 1, 3, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03141. -/
noncomputable def v03141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 52 ⟨5, 254, 1, 3, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03142. -/
noncomputable def v03142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 53 ⟨5, 254, 1, 3, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03143. -/
noncomputable def v03143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 54 ⟨5, 254, 1, 3, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03144. -/
noncomputable def v03144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 55 ⟨5, 254, 1, 3, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03145. -/
noncomputable def v03145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 56 ⟨5, 254, 1, 3, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03146. -/
noncomputable def v03146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 57 ⟨5, 254, 1, 3, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03147. -/
noncomputable def v03147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 58 ⟨5, 254, 1, 4, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03148. -/
noncomputable def v03148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 59 ⟨5, 254, 1, 4, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03149. -/
noncomputable def v03149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 60 ⟨5, 254, 1, 4, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03150. -/
noncomputable def v03150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 61 ⟨5, 254, 1, 4, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03151. -/
noncomputable def v03151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 62 ⟨5, 254, 1, 4, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03152. -/
noncomputable def v03152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 63 ⟨5, 254, 1, 4, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03153. -/
noncomputable def v03153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 64 ⟨5, 254, 1, 4, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03154. -/
noncomputable def v03154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 65 ⟨5, 254, 1, 4, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03155. -/
noncomputable def v03155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 66 ⟨5, 254, 1, 4, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03156. -/
noncomputable def v03156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 67 ⟨5, 254, 1, 4, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03157. -/
noncomputable def v03157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 68 ⟨5, 254, 1, 4, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03158. -/
noncomputable def v03158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 69 ⟨5, 254, 1, 4, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03159. -/
noncomputable def v03159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 70 ⟨5, 254, 1, 4, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03160. -/
noncomputable def v03160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 71 ⟨5, 254, 1, 4, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03161. -/
noncomputable def v03161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 72 ⟨5, 254, 1, 4, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03162. -/
noncomputable def v03162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 73 ⟨5, 254, 1, 4, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03163. -/
noncomputable def v03163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 74 ⟨5, 254, 1, 5, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03164. -/
noncomputable def v03164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 75 ⟨5, 254, 1, 5, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03165. -/
noncomputable def v03165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 76 ⟨5, 254, 1, 5, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03166. -/
noncomputable def v03166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 77 ⟨5, 254, 1, 5, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03167. -/
noncomputable def v03167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 78 ⟨5, 254, 1, 5, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03168. -/
noncomputable def v03168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 79 ⟨5, 254, 1, 5, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03169. -/
noncomputable def v03169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 80 ⟨5, 254, 1, 5, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03170. -/
noncomputable def v03170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 81 ⟨5, 254, 1, 5, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03171. -/
noncomputable def v03171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 82 ⟨5, 254, 1, 5, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03172. -/
noncomputable def v03172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 83 ⟨5, 254, 1, 5, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03173. -/
noncomputable def v03173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 84 ⟨5, 254, 1, 5, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03174. -/
noncomputable def v03174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 85 ⟨5, 254, 1, 5, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03175. -/
noncomputable def v03175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 86 ⟨5, 254, 1, 5, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03176. -/
noncomputable def v03176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 87 ⟨5, 254, 1, 6, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03177. -/
noncomputable def v03177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 88 ⟨5, 254, 1, 6, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03178. -/
noncomputable def v03178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 89 ⟨5, 254, 1, 6, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03179. -/
noncomputable def v03179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 90 ⟨5, 254, 1, 6, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03180. -/
noncomputable def v03180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 91 ⟨5, 254, 1, 6, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03181. -/
noncomputable def v03181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 92 ⟨5, 254, 1, 6, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03182. -/
noncomputable def v03182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 93 ⟨5, 254, 1, 6, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03183. -/
noncomputable def v03183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 94 ⟨5, 254, 1, 6, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03184. -/
noncomputable def v03184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 95 ⟨5, 254, 1, 6, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03185. -/
noncomputable def v03185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 96 ⟨5, 254, 1, 6, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03186. -/
noncomputable def v03186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 97 ⟨5, 254, 1, 6, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03187. -/
noncomputable def v03187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 98 ⟨5, 254, 1, 6, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03188. -/
noncomputable def v03188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 99 ⟨5, 254, 1, 6, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03189. -/
noncomputable def v03189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 100 ⟨5, 254, 1, 6, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03190. -/
noncomputable def v03190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 101 ⟨5, 254, 1, 6, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03191. -/
noncomputable def v03191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 102 ⟨5, 254, 1, 6, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03192. -/
noncomputable def v03192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 103 ⟨5, 254, 1, 6, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03193. -/
noncomputable def v03193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 104 ⟨5, 254, 1, 6, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03194. -/
noncomputable def v03194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 105 ⟨5, 254, 1, 6, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03195. -/
noncomputable def v03195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 106 ⟨5, 254, 1, 6, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03196. -/
noncomputable def v03196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 107 ⟨5, 254, 1, 6, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03197. -/
noncomputable def v03197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 108 ⟨5, 254, 1, 7, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03198. -/
noncomputable def v03198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 109 ⟨5, 254, 1, 7, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03199. -/
noncomputable def v03199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 110 ⟨5, 254, 1, 7, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03200. -/
noncomputable def v03200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 111 ⟨5, 254, 1, 7, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03201. -/
noncomputable def v03201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 112 ⟨5, 254, 1, 7, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03202. -/
noncomputable def v03202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 113 ⟨5, 254, 1, 7, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03203. -/
noncomputable def v03203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 114 ⟨5, 254, 1, 7, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03204. -/
noncomputable def v03204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 115 ⟨5, 254, 1, 7, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03205. -/
noncomputable def v03205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 116 ⟨5, 254, 1, 7, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03206. -/
noncomputable def v03206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 117 ⟨5, 254, 1, 7, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03207. -/
noncomputable def v03207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 118 ⟨5, 254, 1, 7, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03208. -/
noncomputable def v03208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 119 ⟨5, 254, 1, 7, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03209. -/
noncomputable def v03209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 120 ⟨5, 254, 1, 7, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03210. -/
noncomputable def v03210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 121 ⟨5, 254, 1, 7, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03211. -/
noncomputable def v03211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 122 ⟨5, 254, 1, 7, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03212. -/
noncomputable def v03212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 123 ⟨5, 254, 1, 7, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03213. -/
noncomputable def v03213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 124 ⟨5, 254, 1, 7, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03214. -/
noncomputable def v03214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 125 ⟨5, 254, 1, 7, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03215. -/
noncomputable def v03215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 126 ⟨5, 254, 1, 7, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03216. -/
noncomputable def v03216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 127 ⟨5, 254, 1, 7, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03217. -/
noncomputable def v03217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 128 ⟨5, 254, 1, 7, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03218. -/
noncomputable def v03218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 129 ⟨5, 254, 3, 3, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03219. -/
noncomputable def v03219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 130 ⟨5, 254, 3, 3, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03220. -/
noncomputable def v03220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 131 ⟨5, 254, 3, 3, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03221. -/
noncomputable def v03221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 132 ⟨5, 254, 3, 3, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03222. -/
noncomputable def v03222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 133 ⟨5, 254, 3, 3, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03223. -/
noncomputable def v03223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 134 ⟨5, 254, 3, 3, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03224. -/
noncomputable def v03224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 135 ⟨5, 254, 3, 3, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03225. -/
noncomputable def v03225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 136 ⟨5, 254, 3, 3, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03226. -/
noncomputable def v03226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 137 ⟨5, 254, 3, 3, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03227. -/
noncomputable def v03227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 138 ⟨5, 254, 3, 3, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03228. -/
noncomputable def v03228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 139 ⟨5, 254, 3, 3, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03229. -/
noncomputable def v03229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 140 ⟨5, 254, 3, 3, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03230. -/
noncomputable def v03230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 141 ⟨5, 254, 3, 3, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03231. -/
noncomputable def v03231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 142 ⟨5, 254, 3, 3, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03232. -/
noncomputable def v03232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 143 ⟨5, 254, 3, 3, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03233. -/
noncomputable def v03233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 144 ⟨5, 254, 3, 3, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03234. -/
noncomputable def v03234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 145 ⟨5, 254, 3, 6, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03235. -/
noncomputable def v03235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 146 ⟨5, 254, 3, 6, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03236. -/
noncomputable def v03236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 147 ⟨5, 254, 3, 6, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03237. -/
noncomputable def v03237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 148 ⟨5, 254, 3, 6, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03238. -/
noncomputable def v03238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 149 ⟨5, 254, 3, 6, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03239. -/
noncomputable def v03239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 150 ⟨5, 254, 3, 6, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03240. -/
noncomputable def v03240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 151 ⟨5, 254, 3, 6, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03241. -/
noncomputable def v03241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 152 ⟨5, 254, 3, 6, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03242. -/
noncomputable def v03242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 153 ⟨5, 254, 3, 6, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03243. -/
noncomputable def v03243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 154 ⟨5, 254, 3, 6, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03244. -/
noncomputable def v03244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 155 ⟨5, 254, 3, 6, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03245. -/
noncomputable def v03245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 156 ⟨5, 254, 3, 6, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03246. -/
noncomputable def v03246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 157 ⟨5, 254, 3, 7, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03247. -/
noncomputable def v03247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 158 ⟨5, 254, 3, 7, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03248. -/
noncomputable def v03248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 159 ⟨5, 254, 3, 7, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03249. -/
noncomputable def v03249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 160 ⟨5, 254, 3, 7, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03250. -/
noncomputable def v03250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 161 ⟨5, 254, 3, 7, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03251. -/
noncomputable def v03251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 162 ⟨5, 254, 3, 7, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03252. -/
noncomputable def v03252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 163 ⟨5, 254, 3, 7, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03253. -/
noncomputable def v03253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 164 ⟨5, 254, 3, 7, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03254. -/
noncomputable def v03254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 165 ⟨5, 254, 3, 7, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03255. -/
noncomputable def v03255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 166 ⟨5, 254, 3, 7, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03256. -/
noncomputable def v03256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 167 ⟨5, 254, 3, 7, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03257. -/
noncomputable def v03257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 168 ⟨5, 254, 3, 7, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03258. -/
noncomputable def v03258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 169 ⟨5, 254, 3, 7, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03259. -/
noncomputable def v03259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 170 ⟨5, 254, 3, 7, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03260. -/
noncomputable def v03260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 171 ⟨5, 254, 3, 7, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03261. -/
noncomputable def v03261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 172 ⟨5, 254, 3, 7, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03262. -/
noncomputable def v03262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 173 ⟨5, 254, 7, 7, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03263. -/
noncomputable def v03263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 174 ⟨5, 254, 7, 7, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03264. -/
noncomputable def v03264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 175 ⟨5, 254, 7, 7, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03265. -/
noncomputable def v03265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 176 ⟨5, 254, 7, 7, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03266. -/
noncomputable def v03266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 177 ⟨5, 254, 7, 7, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03267. -/
noncomputable def v03267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 178 ⟨5, 254, 7, 7, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03268. -/
noncomputable def v03268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 179 ⟨5, 254, 7, 7, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03269. -/
noncomputable def v03269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 180 ⟨5, 254, 7, 7, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03270. -/
noncomputable def v03270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 181 ⟨5, 254, 7, 7, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03271. -/
noncomputable def v03271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 182 ⟨5, 254, 7, 7, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03272. -/
noncomputable def v03272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 183 ⟨5, 254, 7, 7, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03273. -/
noncomputable def v03273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys254
    EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid 184 ⟨5, 254, 7, 7, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03274. -/
noncomputable def v03274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 0 ⟨5, 255, 0, 0, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03275. -/
noncomputable def v03275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 1 ⟨5, 255, 0, 0, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03276. -/
noncomputable def v03276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 2 ⟨5, 255, 0, 0, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03277. -/
noncomputable def v03277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 3 ⟨5, 255, 0, 0, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03278. -/
noncomputable def v03278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 4 ⟨5, 255, 0, 0, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03279. -/
noncomputable def v03279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 5 ⟨5, 255, 0, 0, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03280. -/
noncomputable def v03280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 6 ⟨5, 255, 0, 0, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03281. -/
noncomputable def v03281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 7 ⟨5, 255, 0, 0, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03282. -/
noncomputable def v03282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 8 ⟨5, 255, 0, 0, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03283. -/
noncomputable def v03283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 9 ⟨5, 255, 0, 0, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03284. -/
noncomputable def v03284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 10 ⟨5, 255, 0, 0, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03285. -/
noncomputable def v03285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 11 ⟨5, 255, 0, 0, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03286. -/
noncomputable def v03286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 12 ⟨5, 255, 0, 1, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03287. -/
noncomputable def v03287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 13 ⟨5, 255, 0, 1, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03288. -/
noncomputable def v03288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 14 ⟨5, 255, 0, 1, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03289. -/
noncomputable def v03289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 15 ⟨5, 255, 0, 1, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03290. -/
noncomputable def v03290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 16 ⟨5, 255, 0, 1, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03291. -/
noncomputable def v03291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 17 ⟨5, 255, 0, 1, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03292. -/
noncomputable def v03292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 18 ⟨5, 255, 0, 1, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03293. -/
noncomputable def v03293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 19 ⟨5, 255, 0, 1, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03294. -/
noncomputable def v03294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 20 ⟨5, 255, 0, 1, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03295. -/
noncomputable def v03295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 21 ⟨5, 255, 0, 1, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03296. -/
noncomputable def v03296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 22 ⟨5, 255, 0, 1, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03297. -/
noncomputable def v03297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 23 ⟨5, 255, 0, 1, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03298. -/
noncomputable def v03298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 24 ⟨5, 255, 0, 1, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03299. -/
noncomputable def v03299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 25 ⟨5, 255, 0, 1, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03300. -/
noncomputable def v03300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 26 ⟨5, 255, 0, 1, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03301. -/
noncomputable def v03301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 27 ⟨5, 255, 0, 1, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03302. -/
noncomputable def v03302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 28 ⟨5, 255, 0, 1, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03303. -/
noncomputable def v03303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 29 ⟨5, 255, 0, 1, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03304. -/
noncomputable def v03304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 30 ⟨5, 255, 0, 1, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03305. -/
noncomputable def v03305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 31 ⟨5, 255, 0, 1, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03306. -/
noncomputable def v03306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 32 ⟨5, 255, 0, 1, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03307. -/
noncomputable def v03307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 33 ⟨5, 255, 0, 3, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03308. -/
noncomputable def v03308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 34 ⟨5, 255, 0, 3, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03309. -/
noncomputable def v03309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 35 ⟨5, 255, 0, 3, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03310. -/
noncomputable def v03310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 36 ⟨5, 255, 0, 3, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03311. -/
noncomputable def v03311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 37 ⟨5, 255, 0, 3, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03312. -/
noncomputable def v03312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 38 ⟨5, 255, 0, 3, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03313. -/
noncomputable def v03313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 39 ⟨5, 255, 0, 3, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03314. -/
noncomputable def v03314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 40 ⟨5, 255, 0, 3, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03315. -/
noncomputable def v03315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 41 ⟨5, 255, 0, 3, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03316. -/
noncomputable def v03316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 42 ⟨5, 255, 0, 3, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03317. -/
noncomputable def v03317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 43 ⟨5, 255, 0, 3, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03318. -/
noncomputable def v03318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 44 ⟨5, 255, 0, 3, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03319. -/
noncomputable def v03319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 45 ⟨5, 255, 0, 3, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03320. -/
noncomputable def v03320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 46 ⟨5, 255, 0, 3, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03321. -/
noncomputable def v03321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 47 ⟨5, 255, 0, 3, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03322. -/
noncomputable def v03322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 48 ⟨5, 255, 0, 3, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03323. -/
noncomputable def v03323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 49 ⟨5, 255, 0, 7, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03324. -/
noncomputable def v03324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 50 ⟨5, 255, 0, 7, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03325. -/
noncomputable def v03325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 51 ⟨5, 255, 0, 7, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03326. -/
noncomputable def v03326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 52 ⟨5, 255, 0, 7, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03327. -/
noncomputable def v03327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 53 ⟨5, 255, 0, 7, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03328. -/
noncomputable def v03328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 54 ⟨5, 255, 0, 7, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03329. -/
noncomputable def v03329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 55 ⟨5, 255, 0, 7, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03330. -/
noncomputable def v03330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 56 ⟨5, 255, 0, 7, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03331. -/
noncomputable def v03331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 57 ⟨5, 255, 0, 7, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03332. -/
noncomputable def v03332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 58 ⟨5, 255, 0, 7, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03333. -/
noncomputable def v03333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 59 ⟨5, 255, 0, 7, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03334. -/
noncomputable def v03334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 60 ⟨5, 255, 0, 7, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03335. -/
noncomputable def v03335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 61 ⟨5, 255, 1, 1, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03336. -/
noncomputable def v03336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 62 ⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03337. -/
noncomputable def v03337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 63 ⟨5, 255, 1, 1, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03338. -/
noncomputable def v03338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 64 ⟨5, 255, 1, 1, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03339. -/
noncomputable def v03339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 65 ⟨5, 255, 1, 1, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03340. -/
noncomputable def v03340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 66 ⟨5, 255, 1, 1, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03341. -/
noncomputable def v03341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 67 ⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03342. -/
noncomputable def v03342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 68 ⟨5, 255, 1, 1, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03343. -/
noncomputable def v03343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 69 ⟨5, 255, 1, 1, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03344. -/
noncomputable def v03344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 70 ⟨5, 255, 1, 1, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03345. -/
noncomputable def v03345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 71 ⟨5, 255, 1, 1, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03346. -/
noncomputable def v03346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 72 ⟨5, 255, 1, 1, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03347. -/
noncomputable def v03347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 73 ⟨5, 255, 1, 1, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03348. -/
noncomputable def v03348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 74 ⟨5, 255, 1, 1, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03349. -/
noncomputable def v03349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 75 ⟨5, 255, 1, 1, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03350. -/
noncomputable def v03350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 76 ⟨5, 255, 1, 1, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03351. -/
noncomputable def v03351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 77 ⟨5, 255, 1, 1, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03352. -/
noncomputable def v03352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 78 ⟨5, 255, 1, 1, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03353. -/
noncomputable def v03353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 79 ⟨5, 255, 1, 1, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03354. -/
noncomputable def v03354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 80 ⟨5, 255, 1, 1, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03355. -/
noncomputable def v03355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 81 ⟨5, 255, 1, 1, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03356. -/
noncomputable def v03356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 82 ⟨5, 255, 1, 2, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03357. -/
noncomputable def v03357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 83 ⟨5, 255, 1, 2, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03358. -/
noncomputable def v03358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 84 ⟨5, 255, 1, 2, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03359. -/
noncomputable def v03359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 85 ⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03360. -/
noncomputable def v03360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 86 ⟨5, 255, 1, 2, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03361. -/
noncomputable def v03361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 87 ⟨5, 255, 1, 2, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03362. -/
noncomputable def v03362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 88 ⟨5, 255, 1, 2, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03363. -/
noncomputable def v03363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 89 ⟨5, 255, 1, 2, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03364. -/
noncomputable def v03364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 90 ⟨5, 255, 1, 2, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03365. -/
noncomputable def v03365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 91 ⟨5, 255, 1, 2, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03366. -/
noncomputable def v03366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 92 ⟨5, 255, 1, 2, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03367. -/
noncomputable def v03367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 93 ⟨5, 255, 1, 2, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03368. -/
noncomputable def v03368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 94 ⟨5, 255, 1, 2, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03369. -/
noncomputable def v03369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 95 ⟨5, 255, 1, 2, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03370. -/
noncomputable def v03370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 96 ⟨5, 255, 1, 2, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03371. -/
noncomputable def v03371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 97 ⟨5, 255, 1, 2, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03372. -/
noncomputable def v03372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 98 ⟨5, 255, 1, 3, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03373. -/
noncomputable def v03373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 99 ⟨5, 255, 1, 3, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03374. -/
noncomputable def v03374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 100 ⟨5, 255, 1, 3, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03375. -/
noncomputable def v03375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 101 ⟨5, 255, 1, 3, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03376. -/
noncomputable def v03376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 102 ⟨5, 255, 1, 3, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03377. -/
noncomputable def v03377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 103 ⟨5, 255, 1, 3, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03378. -/
noncomputable def v03378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 104 ⟨5, 255, 1, 3, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03379. -/
noncomputable def v03379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 105 ⟨5, 255, 1, 3, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03380. -/
noncomputable def v03380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 106 ⟨5, 255, 1, 3, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03381. -/
noncomputable def v03381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 107 ⟨5, 255, 1, 3, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03382. -/
noncomputable def v03382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 108 ⟨5, 255, 1, 3, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03383. -/
noncomputable def v03383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 109 ⟨5, 255, 1, 3, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03384. -/
noncomputable def v03384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 110 ⟨5, 255, 1, 3, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03385. -/
noncomputable def v03385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 111 ⟨5, 255, 1, 3, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03386. -/
noncomputable def v03386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 112 ⟨5, 255, 1, 3, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03387. -/
noncomputable def v03387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 113 ⟨5, 255, 1, 3, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03388. -/
noncomputable def v03388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 114 ⟨5, 255, 1, 3, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03389. -/
noncomputable def v03389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 115 ⟨5, 255, 1, 3, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03390. -/
noncomputable def v03390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 116 ⟨5, 255, 1, 3, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03391. -/
noncomputable def v03391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 117 ⟨5, 255, 1, 3, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03392. -/
noncomputable def v03392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 118 ⟨5, 255, 1, 3, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03393. -/
noncomputable def v03393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 119 ⟨5, 255, 1, 4, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03394. -/
noncomputable def v03394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 120 ⟨5, 255, 1, 4, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03395. -/
noncomputable def v03395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 121 ⟨5, 255, 1, 4, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03396. -/
noncomputable def v03396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 122 ⟨5, 255, 1, 4, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03397. -/
noncomputable def v03397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 123 ⟨5, 255, 1, 4, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03398. -/
noncomputable def v03398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 124 ⟨5, 255, 1, 4, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03399. -/
noncomputable def v03399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 125 ⟨5, 255, 1, 4, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03400. -/
noncomputable def v03400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 126 ⟨5, 255, 1, 4, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03401. -/
noncomputable def v03401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 127 ⟨5, 255, 1, 4, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03402. -/
noncomputable def v03402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 128 ⟨5, 255, 1, 4, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03403. -/
noncomputable def v03403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 129 ⟨5, 255, 1, 4, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03404. -/
noncomputable def v03404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 130 ⟨5, 255, 1, 4, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03405. -/
noncomputable def v03405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 131 ⟨5, 255, 1, 4, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03406. -/
noncomputable def v03406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 132 ⟨5, 255, 1, 4, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03407. -/
noncomputable def v03407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 133 ⟨5, 255, 1, 4, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03408. -/
noncomputable def v03408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 134 ⟨5, 255, 1, 4, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03409. -/
noncomputable def v03409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 135 ⟨5, 255, 1, 5, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03410. -/
noncomputable def v03410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 136 ⟨5, 255, 1, 5, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03411. -/
noncomputable def v03411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 137 ⟨5, 255, 1, 5, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03412. -/
noncomputable def v03412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 138 ⟨5, 255, 1, 5, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03413. -/
noncomputable def v03413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 139 ⟨5, 255, 1, 5, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03414. -/
noncomputable def v03414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 140 ⟨5, 255, 1, 5, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03415. -/
noncomputable def v03415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 141 ⟨5, 255, 1, 5, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03416. -/
noncomputable def v03416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 142 ⟨5, 255, 1, 5, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03417. -/
noncomputable def v03417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 143 ⟨5, 255, 1, 5, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03418. -/
noncomputable def v03418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 144 ⟨5, 255, 1, 5, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03419. -/
noncomputable def v03419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 145 ⟨5, 255, 1, 5, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03420. -/
noncomputable def v03420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 146 ⟨5, 255, 1, 5, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03421. -/
noncomputable def v03421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 147 ⟨5, 255, 1, 5, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03422. -/
noncomputable def v03422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 148 ⟨5, 255, 1, 6, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03423. -/
noncomputable def v03423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 149 ⟨5, 255, 1, 6, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03424. -/
noncomputable def v03424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 150 ⟨5, 255, 1, 6, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03425. -/
noncomputable def v03425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 151 ⟨5, 255, 1, 6, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03426. -/
noncomputable def v03426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 152 ⟨5, 255, 1, 6, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03427. -/
noncomputable def v03427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 153 ⟨5, 255, 1, 6, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03428. -/
noncomputable def v03428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 154 ⟨5, 255, 1, 6, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03429. -/
noncomputable def v03429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 155 ⟨5, 255, 1, 6, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03430. -/
noncomputable def v03430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 156 ⟨5, 255, 1, 6, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03431. -/
noncomputable def v03431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 157 ⟨5, 255, 1, 6, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03432. -/
noncomputable def v03432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 158 ⟨5, 255, 1, 6, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03433. -/
noncomputable def v03433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 159 ⟨5, 255, 1, 6, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03434. -/
noncomputable def v03434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 160 ⟨5, 255, 1, 6, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03435. -/
noncomputable def v03435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 161 ⟨5, 255, 1, 6, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03436. -/
noncomputable def v03436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 162 ⟨5, 255, 1, 6, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03437. -/
noncomputable def v03437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 163 ⟨5, 255, 1, 6, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03438. -/
noncomputable def v03438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 164 ⟨5, 255, 1, 6, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03439. -/
noncomputable def v03439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 165 ⟨5, 255, 1, 6, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03440. -/
noncomputable def v03440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 166 ⟨5, 255, 1, 6, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03441. -/
noncomputable def v03441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 167 ⟨5, 255, 1, 6, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03442. -/
noncomputable def v03442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 168 ⟨5, 255, 1, 6, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03443. -/
noncomputable def v03443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 169 ⟨5, 255, 1, 7, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03444. -/
noncomputable def v03444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 170 ⟨5, 255, 1, 7, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03445. -/
noncomputable def v03445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 171 ⟨5, 255, 1, 7, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03446. -/
noncomputable def v03446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 172 ⟨5, 255, 1, 7, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03447. -/
noncomputable def v03447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 173 ⟨5, 255, 1, 7, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03448. -/
noncomputable def v03448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 174 ⟨5, 255, 1, 7, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03449. -/
noncomputable def v03449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 175 ⟨5, 255, 1, 7, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03450. -/
noncomputable def v03450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 176 ⟨5, 255, 1, 7, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03451. -/
noncomputable def v03451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 177 ⟨5, 255, 1, 7, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03452. -/
noncomputable def v03452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 178 ⟨5, 255, 1, 7, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03453. -/
noncomputable def v03453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 179 ⟨5, 255, 1, 7, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03454. -/
noncomputable def v03454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 180 ⟨5, 255, 1, 7, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03455. -/
noncomputable def v03455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 181 ⟨5, 255, 1, 7, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03456. -/
noncomputable def v03456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 182 ⟨5, 255, 1, 7, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03457. -/
noncomputable def v03457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 183 ⟨5, 255, 1, 7, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03458. -/
noncomputable def v03458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 184 ⟨5, 255, 1, 7, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03459. -/
noncomputable def v03459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 185 ⟨5, 255, 1, 7, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03460. -/
noncomputable def v03460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 186 ⟨5, 255, 1, 7, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03461. -/
noncomputable def v03461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 187 ⟨5, 255, 1, 7, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03462. -/
noncomputable def v03462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 188 ⟨5, 255, 1, 7, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03463. -/
noncomputable def v03463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 189 ⟨5, 255, 1, 7, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03464. -/
noncomputable def v03464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 190 ⟨5, 255, 3, 3, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03465. -/
noncomputable def v03465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 191 ⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03466. -/
noncomputable def v03466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 192 ⟨5, 255, 3, 3, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03467. -/
noncomputable def v03467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 193 ⟨5, 255, 3, 3, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03468. -/
noncomputable def v03468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 194 ⟨5, 255, 3, 3, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03469. -/
noncomputable def v03469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 195 ⟨5, 255, 3, 3, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03470. -/
noncomputable def v03470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 196 ⟨5, 255, 3, 3, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03471. -/
noncomputable def v03471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 197 ⟨5, 255, 3, 3, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03472. -/
noncomputable def v03472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 198 ⟨5, 255, 3, 3, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03473. -/
noncomputable def v03473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 199 ⟨5, 255, 3, 3, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03474. -/
noncomputable def v03474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 200 ⟨5, 255, 3, 3, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03475. -/
noncomputable def v03475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 201 ⟨5, 255, 3, 3, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03476. -/
noncomputable def v03476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 202 ⟨5, 255, 3, 3, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03477. -/
noncomputable def v03477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 203 ⟨5, 255, 3, 3, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03478. -/
noncomputable def v03478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 204 ⟨5, 255, 3, 3, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03479. -/
noncomputable def v03479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 205 ⟨5, 255, 3, 3, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03480. -/
noncomputable def v03480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 206 ⟨5, 255, 3, 6, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03481. -/
noncomputable def v03481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 207 ⟨5, 255, 3, 6, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03482. -/
noncomputable def v03482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 208 ⟨5, 255, 3, 6, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03483. -/
noncomputable def v03483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 209 ⟨5, 255, 3, 6, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03484. -/
noncomputable def v03484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 210 ⟨5, 255, 3, 6, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03485. -/
noncomputable def v03485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 211 ⟨5, 255, 3, 6, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03486. -/
noncomputable def v03486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 212 ⟨5, 255, 3, 6, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03487. -/
noncomputable def v03487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 213 ⟨5, 255, 3, 6, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03488. -/
noncomputable def v03488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 214 ⟨5, 255, 3, 6, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03489. -/
noncomputable def v03489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 215 ⟨5, 255, 3, 6, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03490. -/
noncomputable def v03490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 216 ⟨5, 255, 3, 6, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03491. -/
noncomputable def v03491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 217 ⟨5, 255, 3, 6, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03492. -/
noncomputable def v03492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 218 ⟨5, 255, 3, 7, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03493. -/
noncomputable def v03493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 219 ⟨5, 255, 3, 7, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03494. -/
noncomputable def v03494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 220 ⟨5, 255, 3, 7, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03495. -/
noncomputable def v03495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 221 ⟨5, 255, 3, 7, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03496. -/
noncomputable def v03496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 222 ⟨5, 255, 3, 7, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03497. -/
noncomputable def v03497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 223 ⟨5, 255, 3, 7, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03498. -/
noncomputable def v03498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 224 ⟨5, 255, 3, 7, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03499. -/
noncomputable def v03499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 225 ⟨5, 255, 3, 7, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03500. -/
noncomputable def v03500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 226 ⟨5, 255, 3, 7, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03501. -/
noncomputable def v03501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 227 ⟨5, 255, 3, 7, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03502. -/
noncomputable def v03502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 228 ⟨5, 255, 3, 7, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03503. -/
noncomputable def v03503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 229 ⟨5, 255, 3, 7, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03504. -/
noncomputable def v03504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 230 ⟨5, 255, 3, 7, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03505. -/
noncomputable def v03505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 231 ⟨5, 255, 3, 7, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03506. -/
noncomputable def v03506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 232 ⟨5, 255, 3, 7, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03507. -/
noncomputable def v03507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 233 ⟨5, 255, 3, 7, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03508. -/
noncomputable def v03508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 234 ⟨5, 255, 7, 7, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03509. -/
noncomputable def v03509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 235 ⟨5, 255, 7, 7, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03510. -/
noncomputable def v03510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 236 ⟨5, 255, 7, 7, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03511. -/
noncomputable def v03511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 237 ⟨5, 255, 7, 7, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03512. -/
noncomputable def v03512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 238 ⟨5, 255, 7, 7, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03513. -/
noncomputable def v03513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 239 ⟨5, 255, 7, 7, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03514. -/
noncomputable def v03514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 240 ⟨5, 255, 7, 7, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03515. -/
noncomputable def v03515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 241 ⟨5, 255, 7, 7, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03516. -/
noncomputable def v03516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 242 ⟨5, 255, 7, 7, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03517. -/
noncomputable def v03517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 243 ⟨5, 255, 7, 7, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03518. -/
noncomputable def v03518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 244 ⟨5, 255, 7, 7, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03519. -/
noncomputable def v03519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys255
    EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid 245 ⟨5, 255, 7, 7, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03520. -/
noncomputable def v03520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 0 ⟨5, 495, 0, 0, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03521. -/
noncomputable def v03521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 1 ⟨5, 495, 0, 0, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03522. -/
noncomputable def v03522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 2 ⟨5, 495, 0, 0, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03523. -/
noncomputable def v03523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 3 ⟨5, 495, 0, 0, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03524. -/
noncomputable def v03524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 4 ⟨5, 495, 0, 0, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03525. -/
noncomputable def v03525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 5 ⟨5, 495, 0, 0, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03526. -/
noncomputable def v03526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 6 ⟨5, 495, 0, 0, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03527. -/
noncomputable def v03527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 7 ⟨5, 495, 0, 0, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03528. -/
noncomputable def v03528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 8 ⟨5, 495, 0, 0, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03529. -/
noncomputable def v03529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 9 ⟨5, 495, 0, 0, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03530. -/
noncomputable def v03530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 10 ⟨5, 495, 0, 0, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03531. -/
noncomputable def v03531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 11 ⟨5, 495, 0, 0, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03532. -/
noncomputable def v03532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 12 ⟨5, 495, 0, 0, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03533. -/
noncomputable def v03533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 13 ⟨5, 495, 0, 0, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03534. -/
noncomputable def v03534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 14 ⟨5, 495, 0, 0, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03535. -/
noncomputable def v03535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 15 ⟨5, 495, 0, 0, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03536. -/
noncomputable def v03536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 16 ⟨5, 495, 0, 1, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03537. -/
noncomputable def v03537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 17 ⟨5, 495, 0, 1, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03538. -/
noncomputable def v03538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 18 ⟨5, 495, 0, 1, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03539. -/
noncomputable def v03539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 19 ⟨5, 495, 0, 1, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03540. -/
noncomputable def v03540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 20 ⟨5, 495, 0, 1, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03541. -/
noncomputable def v03541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 21 ⟨5, 495, 0, 1, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03542. -/
noncomputable def v03542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 22 ⟨5, 495, 0, 1, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03543. -/
noncomputable def v03543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 23 ⟨5, 495, 0, 1, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03544. -/
noncomputable def v03544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 24 ⟨5, 495, 0, 1, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03545. -/
noncomputable def v03545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 25 ⟨5, 495, 0, 1, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03546. -/
noncomputable def v03546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 26 ⟨5, 495, 0, 1, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03547. -/
noncomputable def v03547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 27 ⟨5, 495, 0, 1, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03548. -/
noncomputable def v03548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 28 ⟨5, 495, 0, 2, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03549. -/
noncomputable def v03549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 29 ⟨5, 495, 0, 2, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03550. -/
noncomputable def v03550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 30 ⟨5, 495, 0, 2, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03551. -/
noncomputable def v03551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 31 ⟨5, 495, 0, 2, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03552. -/
noncomputable def v03552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 32 ⟨5, 495, 0, 2, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03553. -/
noncomputable def v03553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 33 ⟨5, 495, 0, 2, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03554. -/
noncomputable def v03554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 34 ⟨5, 495, 0, 2, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03555. -/
noncomputable def v03555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 35 ⟨5, 495, 0, 2, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03556. -/
noncomputable def v03556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 36 ⟨5, 495, 0, 2, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03557. -/
noncomputable def v03557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 37 ⟨5, 495, 0, 2, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03558. -/
noncomputable def v03558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 38 ⟨5, 495, 0, 2, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03559. -/
noncomputable def v03559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 39 ⟨5, 495, 0, 2, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03560. -/
noncomputable def v03560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 40 ⟨5, 495, 0, 2, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03561. -/
noncomputable def v03561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 41 ⟨5, 495, 0, 5, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03562. -/
noncomputable def v03562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 42 ⟨5, 495, 0, 5, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03563. -/
noncomputable def v03563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 43 ⟨5, 495, 0, 5, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03564. -/
noncomputable def v03564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 44 ⟨5, 495, 0, 5, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03565. -/
noncomputable def v03565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 45 ⟨5, 495, 0, 5, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03566. -/
noncomputable def v03566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 46 ⟨5, 495, 0, 5, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03567. -/
noncomputable def v03567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 47 ⟨5, 495, 0, 5, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03568. -/
noncomputable def v03568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 48 ⟨5, 495, 0, 5, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03569. -/
noncomputable def v03569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 49 ⟨5, 495, 0, 5, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03570. -/
noncomputable def v03570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 50 ⟨5, 495, 0, 5, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03571. -/
noncomputable def v03571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 51 ⟨5, 495, 0, 5, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03572. -/
noncomputable def v03572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 52 ⟨5, 495, 0, 5, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03573. -/
noncomputable def v03573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 53 ⟨5, 495, 0, 5, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03574. -/
noncomputable def v03574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 54 ⟨5, 495, 0, 5, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03575. -/
noncomputable def v03575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 55 ⟨5, 495, 0, 5, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03576. -/
noncomputable def v03576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 56 ⟨5, 495, 0, 5, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03577. -/
noncomputable def v03577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 57 ⟨5, 495, 0, 5, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03578. -/
noncomputable def v03578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 58 ⟨5, 495, 0, 5, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03579. -/
noncomputable def v03579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 59 ⟨5, 495, 0, 5, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03580. -/
noncomputable def v03580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 60 ⟨5, 495, 0, 5, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03581. -/
noncomputable def v03581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 61 ⟨5, 495, 0, 5, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03582. -/
noncomputable def v03582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 62 ⟨5, 495, 0, 7, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03583. -/
noncomputable def v03583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 63 ⟨5, 495, 0, 7, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03584. -/
noncomputable def v03584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 64 ⟨5, 495, 0, 7, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03585. -/
noncomputable def v03585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 65 ⟨5, 495, 0, 7, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03586. -/
noncomputable def v03586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 66 ⟨5, 495, 0, 7, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03587. -/
noncomputable def v03587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 67 ⟨5, 495, 0, 7, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03588. -/
noncomputable def v03588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 68 ⟨5, 495, 0, 7, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03589. -/
noncomputable def v03589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 69 ⟨5, 495, 0, 7, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03590. -/
noncomputable def v03590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 70 ⟨5, 495, 0, 7, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03591. -/
noncomputable def v03591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 71 ⟨5, 495, 0, 7, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03592. -/
noncomputable def v03592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 72 ⟨5, 495, 0, 7, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03593. -/
noncomputable def v03593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 73 ⟨5, 495, 0, 7, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03594. -/
noncomputable def v03594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 74 ⟨5, 495, 0, 7, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03595. -/
noncomputable def v03595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 75 ⟨5, 495, 0, 7, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03596. -/
noncomputable def v03596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 76 ⟨5, 495, 0, 7, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03597. -/
noncomputable def v03597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 77 ⟨5, 495, 0, 7, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03598. -/
noncomputable def v03598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 78 ⟨5, 495, 0, 7, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03599. -/
noncomputable def v03599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 79 ⟨5, 495, 0, 7, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03600. -/
noncomputable def v03600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 80 ⟨5, 495, 0, 7, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03601. -/
noncomputable def v03601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 81 ⟨5, 495, 0, 7, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03602. -/
noncomputable def v03602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 82 ⟨5, 495, 0, 7, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03603. -/
noncomputable def v03603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 83 ⟨5, 495, 5, 5, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03604. -/
noncomputable def v03604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 84 ⟨5, 495, 5, 5, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03605. -/
noncomputable def v03605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 85 ⟨5, 495, 5, 5, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03606. -/
noncomputable def v03606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 86 ⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03607. -/
noncomputable def v03607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 87 ⟨5, 495, 5, 5, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03608. -/
noncomputable def v03608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 88 ⟨5, 495, 5, 5, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03609. -/
noncomputable def v03609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 89 ⟨5, 495, 5, 5, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03610. -/
noncomputable def v03610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 90 ⟨5, 495, 5, 5, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03611. -/
noncomputable def v03611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 91 ⟨5, 495, 5, 5, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03612. -/
noncomputable def v03612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 92 ⟨5, 495, 5, 5, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03613. -/
noncomputable def v03613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 93 ⟨5, 495, 5, 5, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03614. -/
noncomputable def v03614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 94 ⟨5, 495, 5, 5, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03615. -/
noncomputable def v03615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 95 ⟨5, 495, 5, 5, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03616. -/
noncomputable def v03616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 96 ⟨5, 495, 5, 6, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03617. -/
noncomputable def v03617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 97 ⟨5, 495, 5, 6, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03618. -/
noncomputable def v03618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 98 ⟨5, 495, 5, 6, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03619. -/
noncomputable def v03619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 99 ⟨5, 495, 5, 6, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03620. -/
noncomputable def v03620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 100 ⟨5, 495, 5, 6, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03621. -/
noncomputable def v03621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 101 ⟨5, 495, 5, 6, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03622. -/
noncomputable def v03622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 102 ⟨5, 495, 5, 6, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03623. -/
noncomputable def v03623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 103 ⟨5, 495, 5, 6, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03624. -/
noncomputable def v03624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 104 ⟨5, 495, 5, 6, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03625. -/
noncomputable def v03625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 105 ⟨5, 495, 5, 6, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03626. -/
noncomputable def v03626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 106 ⟨5, 495, 5, 6, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03627. -/
noncomputable def v03627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 107 ⟨5, 495, 5, 6, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03628. -/
noncomputable def v03628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 108 ⟨5, 495, 5, 6, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03629. -/
noncomputable def v03629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 109 ⟨5, 495, 5, 6, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03630. -/
noncomputable def v03630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 110 ⟨5, 495, 5, 6, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03631. -/
noncomputable def v03631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 111 ⟨5, 495, 5, 6, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03632. -/
noncomputable def v03632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 112 ⟨5, 495, 5, 8, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03633. -/
noncomputable def v03633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 113 ⟨5, 495, 5, 8, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03634. -/
noncomputable def v03634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 114 ⟨5, 495, 5, 8, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03635. -/
noncomputable def v03635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 115 ⟨5, 495, 5, 8, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03636. -/
noncomputable def v03636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 116 ⟨5, 495, 5, 8, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03637. -/
noncomputable def v03637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 117 ⟨5, 495, 5, 8, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03638. -/
noncomputable def v03638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 118 ⟨5, 495, 5, 8, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03639. -/
noncomputable def v03639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 119 ⟨5, 495, 5, 8, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03640. -/
noncomputable def v03640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys495
    EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid 120 ⟨5, 495, 5, 8, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03641. -/
noncomputable def v03641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 0 ⟨5, 511, 0, 0, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03642. -/
noncomputable def v03642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 1 ⟨5, 511, 0, 0, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03643. -/
noncomputable def v03643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 2 ⟨5, 511, 0, 0, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03644. -/
noncomputable def v03644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 3 ⟨5, 511, 0, 0, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03645. -/
noncomputable def v03645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 4 ⟨5, 511, 0, 0, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03646. -/
noncomputable def v03646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 5 ⟨5, 511, 0, 0, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03647. -/
noncomputable def v03647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 6 ⟨5, 511, 0, 0, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03648. -/
noncomputable def v03648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 7 ⟨5, 511, 0, 0, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03649. -/
noncomputable def v03649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 8 ⟨5, 511, 0, 0, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03650. -/
noncomputable def v03650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 9 ⟨5, 511, 0, 0, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03651. -/
noncomputable def v03651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 10 ⟨5, 511, 0, 0, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03652. -/
noncomputable def v03652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 11 ⟨5, 511, 0, 0, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03653. -/
noncomputable def v03653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 12 ⟨5, 511, 0, 1, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03654. -/
noncomputable def v03654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 13 ⟨5, 511, 0, 1, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03655. -/
noncomputable def v03655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 14 ⟨5, 511, 0, 1, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03656. -/
noncomputable def v03656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 15 ⟨5, 511, 0, 1, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03657. -/
noncomputable def v03657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 16 ⟨5, 511, 0, 1, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03658. -/
noncomputable def v03658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 17 ⟨5, 511, 0, 1, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03659. -/
noncomputable def v03659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 18 ⟨5, 511, 0, 1, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03660. -/
noncomputable def v03660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 19 ⟨5, 511, 0, 1, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03661. -/
noncomputable def v03661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 20 ⟨5, 511, 0, 1, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03662. -/
noncomputable def v03662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 21 ⟨5, 511, 0, 1, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03663. -/
noncomputable def v03663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 22 ⟨5, 511, 0, 1, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03664. -/
noncomputable def v03664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 23 ⟨5, 511, 0, 1, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03665. -/
noncomputable def v03665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 24 ⟨5, 511, 0, 2, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03666. -/
noncomputable def v03666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 25 ⟨5, 511, 0, 2, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03667. -/
noncomputable def v03667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 26 ⟨5, 511, 0, 2, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03668. -/
noncomputable def v03668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 27 ⟨5, 511, 0, 2, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03669. -/
noncomputable def v03669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 28 ⟨5, 511, 0, 2, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03670. -/
noncomputable def v03670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 29 ⟨5, 511, 0, 2, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03671. -/
noncomputable def v03671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 30 ⟨5, 511, 0, 2, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03672. -/
noncomputable def v03672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 31 ⟨5, 511, 0, 2, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03673. -/
noncomputable def v03673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 32 ⟨5, 511, 0, 2, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03674. -/
noncomputable def v03674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 33 ⟨5, 511, 0, 2, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03675. -/
noncomputable def v03675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 34 ⟨5, 511, 0, 2, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03676. -/
noncomputable def v03676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 35 ⟨5, 511, 0, 2, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03677. -/
noncomputable def v03677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 36 ⟨5, 511, 0, 2, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03678. -/
noncomputable def v03678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 37 ⟨5, 511, 0, 2, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03679. -/
noncomputable def v03679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 38 ⟨5, 511, 0, 2, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03680. -/
noncomputable def v03680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 39 ⟨5, 511, 0, 2, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03681. -/
noncomputable def v03681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 40 ⟨5, 511, 0, 2, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03682. -/
noncomputable def v03682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 41 ⟨5, 511, 0, 2, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03683. -/
noncomputable def v03683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 42 ⟨5, 511, 0, 2, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03684. -/
noncomputable def v03684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 43 ⟨5, 511, 0, 2, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03685. -/
noncomputable def v03685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 44 ⟨5, 511, 0, 2, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03686. -/
noncomputable def v03686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 45 ⟨5, 511, 0, 7, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03687. -/
noncomputable def v03687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 46 ⟨5, 511, 0, 7, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03688. -/
noncomputable def v03688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 47 ⟨5, 511, 0, 7, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03689. -/
noncomputable def v03689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 48 ⟨5, 511, 0, 7, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03690. -/
noncomputable def v03690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 49 ⟨5, 511, 0, 7, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03691. -/
noncomputable def v03691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 50 ⟨5, 511, 0, 7, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03692. -/
noncomputable def v03692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 51 ⟨5, 511, 0, 7, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03693. -/
noncomputable def v03693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 52 ⟨5, 511, 0, 7, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03694. -/
noncomputable def v03694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 53 ⟨5, 511, 0, 7, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03695. -/
noncomputable def v03695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 54 ⟨5, 511, 0, 7, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03696. -/
noncomputable def v03696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 55 ⟨5, 511, 0, 7, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03697. -/
noncomputable def v03697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 56 ⟨5, 511, 0, 7, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03698. -/
noncomputable def v03698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 57 ⟨5, 511, 0, 7, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03699. -/
noncomputable def v03699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 58 ⟨5, 511, 0, 7, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03700. -/
noncomputable def v03700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 59 ⟨5, 511, 0, 7, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03701. -/
noncomputable def v03701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 60 ⟨5, 511, 0, 7, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03702. -/
noncomputable def v03702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 61 ⟨5, 511, 2, 2, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03703. -/
noncomputable def v03703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 62 ⟨5, 511, 2, 2, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03704. -/
noncomputable def v03704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 63 ⟨5, 511, 2, 2, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03705. -/
noncomputable def v03705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 64 ⟨5, 511, 2, 2, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03706. -/
noncomputable def v03706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 65 ⟨5, 511, 2, 2, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03707. -/
noncomputable def v03707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 66 ⟨5, 511, 2, 2, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03708. -/
noncomputable def v03708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 67 ⟨5, 511, 2, 2, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03709. -/
noncomputable def v03709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 68 ⟨5, 511, 2, 2, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03710. -/
noncomputable def v03710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 69 ⟨5, 511, 2, 2, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03711. -/
noncomputable def v03711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 70 ⟨5, 511, 2, 2, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03712. -/
noncomputable def v03712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 71 ⟨5, 511, 2, 2, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03713. -/
noncomputable def v03713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 72 ⟨5, 511, 2, 2, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03714. -/
noncomputable def v03714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 73 ⟨5, 511, 2, 2, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03715. -/
noncomputable def v03715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 74 ⟨5, 511, 2, 2, #[1, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03716. -/
noncomputable def v03716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 75 ⟨5, 511, 2, 2, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03717. -/
noncomputable def v03717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 76 ⟨5, 511, 2, 2, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03718. -/
noncomputable def v03718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 77 ⟨5, 511, 2, 3, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03719. -/
noncomputable def v03719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 78 ⟨5, 511, 2, 3, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03720. -/
noncomputable def v03720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 79 ⟨5, 511, 2, 3, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03721. -/
noncomputable def v03721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 80 ⟨5, 511, 2, 3, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03722. -/
noncomputable def v03722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 81 ⟨5, 511, 2, 3, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03723. -/
noncomputable def v03723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 82 ⟨5, 511, 2, 3, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03724. -/
noncomputable def v03724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 83 ⟨5, 511, 2, 3, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03725. -/
noncomputable def v03725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 84 ⟨5, 511, 2, 3, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03726. -/
noncomputable def v03726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 85 ⟨5, 511, 2, 3, #[1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03727. -/
noncomputable def v03727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 86 ⟨5, 511, 2, 3, #[1, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03728. -/
noncomputable def v03728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 87 ⟨5, 511, 2, 3, #[1, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03729. -/
noncomputable def v03729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 88 ⟨5, 511, 2, 3, #[2, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03730. -/
noncomputable def v03730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 89 ⟨5, 511, 2, 5, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03731. -/
noncomputable def v03731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 90 ⟨5, 511, 2, 5, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03732. -/
noncomputable def v03732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 91 ⟨5, 511, 2, 5, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03733. -/
noncomputable def v03733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 92 ⟨5, 511, 2, 5, #[0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03734. -/
noncomputable def v03734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 93 ⟨5, 511, 2, 5, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03735. -/
noncomputable def v03735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 94 ⟨5, 511, 2, 5, #[0, 0, 0, 2, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03736. -/
noncomputable def v03736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 95 ⟨5, 511, 2, 5, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03737. -/
noncomputable def v03737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 96 ⟨5, 511, 2, 5, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03738. -/
noncomputable def v03738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 97 ⟨5, 511, 2, 5, #[0, 0, 1, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03739. -/
noncomputable def v03739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 98 ⟨5, 511, 2, 5, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03740. -/
noncomputable def v03740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 99 ⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03741. -/
noncomputable def v03741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 100 ⟨5, 511, 2, 5, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03742. -/
noncomputable def v03742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 101 ⟨5, 511, 2, 5, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03743. -/
noncomputable def v03743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 102 ⟨5, 511, 2, 5, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03744. -/
noncomputable def v03744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 103 ⟨5, 511, 2, 5, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03745. -/
noncomputable def v03745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 104 ⟨5, 511, 2, 5, #[1, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03746. -/
noncomputable def v03746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 105 ⟨5, 511, 2, 6, #[0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03747. -/
noncomputable def v03747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 106 ⟨5, 511, 2, 6, #[0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03748. -/
noncomputable def v03748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 107 ⟨5, 511, 2, 6, #[0, 0, 0, 0, 2]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03749. -/
noncomputable def v03749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 108 ⟨5, 511, 2, 6, #[0, 0, 0, 1, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03750. -/
noncomputable def v03750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 109 ⟨5, 511, 2, 6, #[0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03751. -/
noncomputable def v03751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 110 ⟨5, 511, 2, 6, #[0, 0, 1, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03752. -/
noncomputable def v03752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 111 ⟨5, 511, 2, 6, #[0, 0, 2, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03753. -/
noncomputable def v03753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 112 ⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03754. -/
noncomputable def v03754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 113 ⟨5, 511, 2, 6, #[0, 1, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03755. -/
noncomputable def v03755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 114 ⟨5, 511, 2, 6, #[0, 1, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03756. -/
noncomputable def v03756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 115 ⟨5, 511, 2, 6, #[0, 1, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03757. -/
noncomputable def v03757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 116 ⟨5, 511, 2, 6, #[0, 2, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 03758. -/
noncomputable def v03758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size5.keys511
    EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid 117 ⟨5, 511, 2, 6, #[1, 1, 0, 0, 0]⟩
    rfl
end EN.Certificate.SharedKeys
