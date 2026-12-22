/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The verified pattern and serialization equality for canonical key entry 05066. -/
noncomputable def v05066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 0 ⟨6, 694, 1, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05067. -/
noncomputable def v05067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 1 ⟨6, 694, 1, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05068. -/
noncomputable def v05068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 2 ⟨6, 694, 1, 1, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05069. -/
noncomputable def v05069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 3 ⟨6, 694, 1, 1, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05070. -/
noncomputable def v05070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 4 ⟨6, 694, 1, 1, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05071. -/
noncomputable def v05071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 5 ⟨6, 694, 1, 1, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05072. -/
noncomputable def v05072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 6 ⟨6, 694, 1, 1, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05073. -/
noncomputable def v05073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 7 ⟨6, 694, 1, 2, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05074. -/
noncomputable def v05074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 8 ⟨6, 694, 1, 2, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05075. -/
noncomputable def v05075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 9 ⟨6, 694, 1, 2, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05076. -/
noncomputable def v05076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 10 ⟨6, 694, 1, 2, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05077. -/
noncomputable def v05077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 11 ⟨6, 694, 1, 2, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05078. -/
noncomputable def v05078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 12 ⟨6, 694, 1, 2, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05079. -/
noncomputable def v05079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 13 ⟨6, 694, 1, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05080. -/
noncomputable def v05080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 14 ⟨6, 694, 1, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05081. -/
noncomputable def v05081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 15 ⟨6, 694, 1, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05082. -/
noncomputable def v05082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 16 ⟨6, 694, 1, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05083. -/
noncomputable def v05083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 17 ⟨6, 694, 1, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05084. -/
noncomputable def v05084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 18 ⟨6, 694, 1, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05085. -/
noncomputable def v05085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 19 ⟨6, 694, 1, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05086. -/
noncomputable def v05086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 20 ⟨6, 694, 1, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05087. -/
noncomputable def v05087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 21 ⟨6, 694, 1, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05088. -/
noncomputable def v05088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 22 ⟨6, 694, 1, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05089. -/
noncomputable def v05089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 23 ⟨6, 694, 1, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05090. -/
noncomputable def v05090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 24 ⟨6, 694, 1, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05091. -/
noncomputable def v05091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 25 ⟨6, 694, 1, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05092. -/
noncomputable def v05092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 26 ⟨6, 694, 1, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05093. -/
noncomputable def v05093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 27 ⟨6, 694, 1, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05094. -/
noncomputable def v05094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 28 ⟨6, 694, 1, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05095. -/
noncomputable def v05095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 29 ⟨6, 694, 1, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05096. -/
noncomputable def v05096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 30 ⟨6, 694, 1, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05097. -/
noncomputable def v05097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 31 ⟨6, 694, 1, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05098. -/
noncomputable def v05098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 32 ⟨6, 694, 1, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05099. -/
noncomputable def v05099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 33 ⟨6, 694, 1, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05100. -/
noncomputable def v05100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 34 ⟨6, 694, 1, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05101. -/
noncomputable def v05101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 35 ⟨6, 694, 1, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05102. -/
noncomputable def v05102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 36 ⟨6, 694, 1, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05103. -/
noncomputable def v05103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 37 ⟨6, 694, 1, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05104. -/
noncomputable def v05104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 38 ⟨6, 694, 1, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05105. -/
noncomputable def v05105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 39 ⟨6, 694, 1, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05106. -/
noncomputable def v05106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 40 ⟨6, 694, 1, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05107. -/
noncomputable def v05107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 41 ⟨6, 694, 1, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05108. -/
noncomputable def v05108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 42 ⟨6, 694, 2, 2, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05109. -/
noncomputable def v05109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 43 ⟨6, 694, 2, 2, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05110. -/
noncomputable def v05110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 44 ⟨6, 694, 2, 2, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05111. -/
noncomputable def v05111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 45 ⟨6, 694, 2, 2, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05112. -/
noncomputable def v05112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 46 ⟨6, 694, 2, 2, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05113. -/
noncomputable def v05113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 47 ⟨6, 694, 2, 2, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05114. -/
noncomputable def v05114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 48 ⟨6, 694, 2, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05115. -/
noncomputable def v05115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 49 ⟨6, 694, 2, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05116. -/
noncomputable def v05116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 50 ⟨6, 694, 2, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05117. -/
noncomputable def v05117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 51 ⟨6, 694, 2, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05118. -/
noncomputable def v05118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 52 ⟨6, 694, 2, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05119. -/
noncomputable def v05119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 53 ⟨6, 694, 2, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05120. -/
noncomputable def v05120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 54 ⟨6, 694, 2, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05121. -/
noncomputable def v05121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 55 ⟨6, 694, 2, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05122. -/
noncomputable def v05122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 56 ⟨6, 694, 2, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05123. -/
noncomputable def v05123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 57 ⟨6, 694, 2, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05124. -/
noncomputable def v05124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 58 ⟨6, 694, 2, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05125. -/
noncomputable def v05125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 59 ⟨6, 694, 2, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05126. -/
noncomputable def v05126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 60 ⟨6, 694, 2, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05127. -/
noncomputable def v05127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 61 ⟨6, 694, 2, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05128. -/
noncomputable def v05128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 62 ⟨6, 694, 2, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05129. -/
noncomputable def v05129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 63 ⟨6, 694, 2, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05130. -/
noncomputable def v05130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 64 ⟨6, 694, 2, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05131. -/
noncomputable def v05131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 65 ⟨6, 694, 2, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05132. -/
noncomputable def v05132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 66 ⟨6, 694, 2, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05133. -/
noncomputable def v05133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 67 ⟨6, 694, 2, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05134. -/
noncomputable def v05134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 68 ⟨6, 694, 2, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05135. -/
noncomputable def v05135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 69 ⟨6, 694, 2, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05136. -/
noncomputable def v05136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 70 ⟨6, 694, 2, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05137. -/
noncomputable def v05137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 71 ⟨6, 694, 2, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05138. -/
noncomputable def v05138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 72 ⟨6, 694, 2, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05139. -/
noncomputable def v05139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 73 ⟨6, 694, 2, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05140. -/
noncomputable def v05140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 74 ⟨6, 694, 2, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05141. -/
noncomputable def v05141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 75 ⟨6, 694, 2, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05142. -/
noncomputable def v05142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 76 ⟨6, 694, 2, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05143. -/
noncomputable def v05143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 77 ⟨6, 694, 4, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05144. -/
noncomputable def v05144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 78 ⟨6, 694, 4, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05145. -/
noncomputable def v05145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 79 ⟨6, 694, 4, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05146. -/
noncomputable def v05146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 80 ⟨6, 694, 4, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05147. -/
noncomputable def v05147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 81 ⟨6, 694, 4, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05148. -/
noncomputable def v05148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 82 ⟨6, 694, 4, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05149. -/
noncomputable def v05149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 83 ⟨6, 694, 4, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05150. -/
noncomputable def v05150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 84 ⟨6, 694, 4, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05151. -/
noncomputable def v05151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 85 ⟨6, 694, 4, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05152. -/
noncomputable def v05152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 86 ⟨6, 694, 4, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05153. -/
noncomputable def v05153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 87 ⟨6, 694, 4, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05154. -/
noncomputable def v05154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 88 ⟨6, 694, 4, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05155. -/
noncomputable def v05155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 89 ⟨6, 694, 4, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05156. -/
noncomputable def v05156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 90 ⟨6, 694, 4, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05157. -/
noncomputable def v05157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 91 ⟨6, 694, 4, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05158. -/
noncomputable def v05158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 92 ⟨6, 694, 4, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05159. -/
noncomputable def v05159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 93 ⟨6, 694, 4, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05160. -/
noncomputable def v05160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 94 ⟨6, 694, 4, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05161. -/
noncomputable def v05161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 95 ⟨6, 694, 4, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05162. -/
noncomputable def v05162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 96 ⟨6, 694, 4, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05163. -/
noncomputable def v05163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 97 ⟨6, 694, 4, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05164. -/
noncomputable def v05164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 98 ⟨6, 694, 4, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05165. -/
noncomputable def v05165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 99 ⟨6, 694, 4, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05166. -/
noncomputable def v05166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 100 ⟨6, 694, 4, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05167. -/
noncomputable def v05167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 101 ⟨6, 694, 4, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05168. -/
noncomputable def v05168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 102 ⟨6, 694, 4, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05169. -/
noncomputable def v05169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 103 ⟨6, 694, 4, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05170. -/
noncomputable def v05170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 104 ⟨6, 694, 4, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05171. -/
noncomputable def v05171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 105 ⟨6, 694, 5, 5, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05172. -/
noncomputable def v05172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 106 ⟨6, 694, 5, 5, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05173. -/
noncomputable def v05173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 107 ⟨6, 694, 5, 5, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05174. -/
noncomputable def v05174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 108 ⟨6, 694, 5, 5, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05175. -/
noncomputable def v05175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 109 ⟨6, 694, 5, 5, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05176. -/
noncomputable def v05176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 110 ⟨6, 694, 5, 5, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05177. -/
noncomputable def v05177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 111 ⟨6, 694, 5, 5, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05178. -/
noncomputable def v05178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 112 ⟨6, 694, 5, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05179. -/
noncomputable def v05179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 113 ⟨6, 694, 5, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05180. -/
noncomputable def v05180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 114 ⟨6, 694, 5, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05181. -/
noncomputable def v05181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 115 ⟨6, 694, 5, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05182. -/
noncomputable def v05182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 116 ⟨6, 694, 5, 7, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05183. -/
noncomputable def v05183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 117 ⟨6, 694, 5, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05184. -/
noncomputable def v05184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 118 ⟨6, 694, 5, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05185. -/
noncomputable def v05185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 119 ⟨6, 694, 5, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05186. -/
noncomputable def v05186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 120 ⟨6, 694, 5, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05187. -/
noncomputable def v05187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 121 ⟨6, 694, 5, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05188. -/
noncomputable def v05188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 122 ⟨6, 694, 5, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05189. -/
noncomputable def v05189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 123 ⟨6, 694, 5, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05190. -/
noncomputable def v05190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 124 ⟨6, 694, 5, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05191. -/
noncomputable def v05191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 125 ⟨6, 694, 5, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05192. -/
noncomputable def v05192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 126 ⟨6, 694, 7, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05193. -/
noncomputable def v05193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 127 ⟨6, 694, 7, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05194. -/
noncomputable def v05194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 128 ⟨6, 694, 7, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05195. -/
noncomputable def v05195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 129 ⟨6, 694, 7, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05196. -/
noncomputable def v05196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 130 ⟨6, 694, 7, 7, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05197. -/
noncomputable def v05197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 131 ⟨6, 694, 7, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05198. -/
noncomputable def v05198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 132 ⟨6, 694, 7, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05199. -/
noncomputable def v05199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 133 ⟨6, 694, 7, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05200. -/
noncomputable def v05200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 134 ⟨6, 694, 7, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05201. -/
noncomputable def v05201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 135 ⟨6, 694, 7, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05202. -/
noncomputable def v05202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 136 ⟨6, 694, 7, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05203. -/
noncomputable def v05203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 137 ⟨6, 694, 7, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05204. -/
noncomputable def v05204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 138 ⟨6, 694, 7, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05205. -/
noncomputable def v05205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 139 ⟨6, 694, 7, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05206. -/
noncomputable def v05206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 140 ⟨6, 694, 9, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05207. -/
noncomputable def v05207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 141 ⟨6, 694, 9, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05208. -/
noncomputable def v05208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 142 ⟨6, 694, 9, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05209. -/
noncomputable def v05209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 143 ⟨6, 694, 9, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05210. -/
noncomputable def v05210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 144 ⟨6, 694, 9, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05211. -/
noncomputable def v05211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 145 ⟨6, 694, 9, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05212. -/
noncomputable def v05212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys694
    EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid 146 ⟨6, 694, 9, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05213. -/
noncomputable def v05213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 0 ⟨6, 695, 0, 0, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05214. -/
noncomputable def v05214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 1 ⟨6, 695, 0, 0, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05215. -/
noncomputable def v05215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 2 ⟨6, 695, 0, 0, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05216. -/
noncomputable def v05216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 3 ⟨6, 695, 0, 0, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05217. -/
noncomputable def v05217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 4 ⟨6, 695, 0, 0, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05218. -/
noncomputable def v05218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 5 ⟨6, 695, 0, 0, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05219. -/
noncomputable def v05219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 6 ⟨6, 695, 0, 0, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05220. -/
noncomputable def v05220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 7 ⟨6, 695, 0, 1, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05221. -/
noncomputable def v05221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 8 ⟨6, 695, 0, 1, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05222. -/
noncomputable def v05222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 9 ⟨6, 695, 0, 1, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05223. -/
noncomputable def v05223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 10 ⟨6, 695, 0, 1, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05224. -/
noncomputable def v05224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 11 ⟨6, 695, 0, 1, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05225. -/
noncomputable def v05225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 12 ⟨6, 695, 0, 1, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05226. -/
noncomputable def v05226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 13 ⟨6, 695, 0, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05227. -/
noncomputable def v05227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 14 ⟨6, 695, 0, 2, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05228. -/
noncomputable def v05228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 15 ⟨6, 695, 0, 2, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05229. -/
noncomputable def v05229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 16 ⟨6, 695, 0, 2, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05230. -/
noncomputable def v05230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 17 ⟨6, 695, 0, 2, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05231. -/
noncomputable def v05231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 18 ⟨6, 695, 0, 2, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05232. -/
noncomputable def v05232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 19 ⟨6, 695, 0, 2, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05233. -/
noncomputable def v05233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 20 ⟨6, 695, 0, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05234. -/
noncomputable def v05234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 21 ⟨6, 695, 0, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05235. -/
noncomputable def v05235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 22 ⟨6, 695, 0, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05236. -/
noncomputable def v05236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 23 ⟨6, 695, 0, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05237. -/
noncomputable def v05237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 24 ⟨6, 695, 0, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05238. -/
noncomputable def v05238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 25 ⟨6, 695, 0, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05239. -/
noncomputable def v05239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 26 ⟨6, 695, 0, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05240. -/
noncomputable def v05240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 27 ⟨6, 695, 0, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05241. -/
noncomputable def v05241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 28 ⟨6, 695, 0, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05242. -/
noncomputable def v05242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 29 ⟨6, 695, 0, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05243. -/
noncomputable def v05243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 30 ⟨6, 695, 0, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05244. -/
noncomputable def v05244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 31 ⟨6, 695, 0, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05245. -/
noncomputable def v05245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 32 ⟨6, 695, 0, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05246. -/
noncomputable def v05246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 33 ⟨6, 695, 0, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05247. -/
noncomputable def v05247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 34 ⟨6, 695, 0, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05248. -/
noncomputable def v05248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 35 ⟨6, 695, 0, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05249. -/
noncomputable def v05249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 36 ⟨6, 695, 0, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05250. -/
noncomputable def v05250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 37 ⟨6, 695, 0, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05251. -/
noncomputable def v05251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 38 ⟨6, 695, 0, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05252. -/
noncomputable def v05252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 39 ⟨6, 695, 0, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05253. -/
noncomputable def v05253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 40 ⟨6, 695, 0, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05254. -/
noncomputable def v05254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 41 ⟨6, 695, 0, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05255. -/
noncomputable def v05255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 42 ⟨6, 695, 0, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05256. -/
noncomputable def v05256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 43 ⟨6, 695, 0, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05257. -/
noncomputable def v05257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 44 ⟨6, 695, 0, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05258. -/
noncomputable def v05258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 45 ⟨6, 695, 0, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05259. -/
noncomputable def v05259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 46 ⟨6, 695, 0, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05260. -/
noncomputable def v05260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 47 ⟨6, 695, 0, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05261. -/
noncomputable def v05261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 48 ⟨6, 695, 0, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05262. -/
noncomputable def v05262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 49 ⟨6, 695, 1, 1, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05263. -/
noncomputable def v05263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 50 ⟨6, 695, 1, 1, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05264. -/
noncomputable def v05264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 51 ⟨6, 695, 1, 1, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05265. -/
noncomputable def v05265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 52 ⟨6, 695, 1, 1, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05266. -/
noncomputable def v05266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 53 ⟨6, 695, 1, 1, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05267. -/
noncomputable def v05267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 54 ⟨6, 695, 1, 1, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05268. -/
noncomputable def v05268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 55 ⟨6, 695, 1, 1, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05269. -/
noncomputable def v05269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 56 ⟨6, 695, 1, 2, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05270. -/
noncomputable def v05270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 57 ⟨6, 695, 1, 2, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05271. -/
noncomputable def v05271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 58 ⟨6, 695, 1, 2, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05272. -/
noncomputable def v05272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 59 ⟨6, 695, 1, 2, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05273. -/
noncomputable def v05273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 60 ⟨6, 695, 1, 2, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05274. -/
noncomputable def v05274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 61 ⟨6, 695, 1, 2, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05275. -/
noncomputable def v05275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 62 ⟨6, 695, 1, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05276. -/
noncomputable def v05276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 63 ⟨6, 695, 1, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05277. -/
noncomputable def v05277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 64 ⟨6, 695, 1, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05278. -/
noncomputable def v05278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 65 ⟨6, 695, 1, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05279. -/
noncomputable def v05279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 66 ⟨6, 695, 1, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05280. -/
noncomputable def v05280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 67 ⟨6, 695, 1, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05281. -/
noncomputable def v05281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 68 ⟨6, 695, 1, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05282. -/
noncomputable def v05282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 69 ⟨6, 695, 1, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05283. -/
noncomputable def v05283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 70 ⟨6, 695, 1, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05284. -/
noncomputable def v05284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 71 ⟨6, 695, 1, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05285. -/
noncomputable def v05285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 72 ⟨6, 695, 1, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05286. -/
noncomputable def v05286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 73 ⟨6, 695, 1, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05287. -/
noncomputable def v05287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 74 ⟨6, 695, 1, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05288. -/
noncomputable def v05288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 75 ⟨6, 695, 1, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05289. -/
noncomputable def v05289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 76 ⟨6, 695, 1, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05290. -/
noncomputable def v05290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 77 ⟨6, 695, 1, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05291. -/
noncomputable def v05291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 78 ⟨6, 695, 1, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05292. -/
noncomputable def v05292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 79 ⟨6, 695, 1, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05293. -/
noncomputable def v05293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 80 ⟨6, 695, 1, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05294. -/
noncomputable def v05294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 81 ⟨6, 695, 1, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05295. -/
noncomputable def v05295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 82 ⟨6, 695, 1, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05296. -/
noncomputable def v05296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 83 ⟨6, 695, 1, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05297. -/
noncomputable def v05297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 84 ⟨6, 695, 1, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05298. -/
noncomputable def v05298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 85 ⟨6, 695, 1, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05299. -/
noncomputable def v05299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 86 ⟨6, 695, 1, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05300. -/
noncomputable def v05300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 87 ⟨6, 695, 1, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05301. -/
noncomputable def v05301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 88 ⟨6, 695, 1, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05302. -/
noncomputable def v05302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 89 ⟨6, 695, 1, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05303. -/
noncomputable def v05303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 90 ⟨6, 695, 1, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05304. -/
noncomputable def v05304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 91 ⟨6, 695, 2, 2, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05305. -/
noncomputable def v05305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 92 ⟨6, 695, 2, 2, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05306. -/
noncomputable def v05306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 93 ⟨6, 695, 2, 2, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05307. -/
noncomputable def v05307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 94 ⟨6, 695, 2, 2, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05308. -/
noncomputable def v05308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 95 ⟨6, 695, 2, 2, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05309. -/
noncomputable def v05309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 96 ⟨6, 695, 2, 2, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05310. -/
noncomputable def v05310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 97 ⟨6, 695, 2, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05311. -/
noncomputable def v05311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 98 ⟨6, 695, 2, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05312. -/
noncomputable def v05312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 99 ⟨6, 695, 2, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05313. -/
noncomputable def v05313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 100 ⟨6, 695, 2, 4, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05314. -/
noncomputable def v05314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 101 ⟨6, 695, 2, 4, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05315. -/
noncomputable def v05315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 102 ⟨6, 695, 2, 4, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05316. -/
noncomputable def v05316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 103 ⟨6, 695, 2, 4, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05317. -/
noncomputable def v05317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 104 ⟨6, 695, 2, 4, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05318. -/
noncomputable def v05318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 105 ⟨6, 695, 2, 5, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05319. -/
noncomputable def v05319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 106 ⟨6, 695, 2, 5, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05320. -/
noncomputable def v05320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 107 ⟨6, 695, 2, 5, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05321. -/
noncomputable def v05321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 108 ⟨6, 695, 2, 5, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05322. -/
noncomputable def v05322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 109 ⟨6, 695, 2, 5, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05323. -/
noncomputable def v05323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 110 ⟨6, 695, 2, 5, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05324. -/
noncomputable def v05324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 111 ⟨6, 695, 2, 5, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05325. -/
noncomputable def v05325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 112 ⟨6, 695, 2, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05326. -/
noncomputable def v05326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 113 ⟨6, 695, 2, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05327. -/
noncomputable def v05327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 114 ⟨6, 695, 2, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05328. -/
noncomputable def v05328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 115 ⟨6, 695, 2, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05329. -/
noncomputable def v05329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 116 ⟨6, 695, 2, 7, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05330. -/
noncomputable def v05330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 117 ⟨6, 695, 2, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05331. -/
noncomputable def v05331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 118 ⟨6, 695, 2, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05332. -/
noncomputable def v05332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 119 ⟨6, 695, 2, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05333. -/
noncomputable def v05333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 120 ⟨6, 695, 2, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05334. -/
noncomputable def v05334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 121 ⟨6, 695, 2, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05335. -/
noncomputable def v05335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 122 ⟨6, 695, 2, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05336. -/
noncomputable def v05336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 123 ⟨6, 695, 2, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05337. -/
noncomputable def v05337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 124 ⟨6, 695, 2, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05338. -/
noncomputable def v05338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 125 ⟨6, 695, 2, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05339. -/
noncomputable def v05339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 126 ⟨6, 695, 4, 4, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05340. -/
noncomputable def v05340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 127 ⟨6, 695, 4, 4, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05341. -/
noncomputable def v05341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 128 ⟨6, 695, 4, 4, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05342. -/
noncomputable def v05342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 129 ⟨6, 695, 4, 4, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05343. -/
noncomputable def v05343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 130 ⟨6, 695, 4, 4, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05344. -/
noncomputable def v05344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 131 ⟨6, 695, 4, 4, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05345. -/
noncomputable def v05345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 132 ⟨6, 695, 4, 4, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05346. -/
noncomputable def v05346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 133 ⟨6, 695, 4, 5, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05347. -/
noncomputable def v05347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 134 ⟨6, 695, 4, 5, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05348. -/
noncomputable def v05348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 135 ⟨6, 695, 4, 5, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05349. -/
noncomputable def v05349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 136 ⟨6, 695, 4, 5, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05350. -/
noncomputable def v05350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 137 ⟨6, 695, 4, 5, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05351. -/
noncomputable def v05351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 138 ⟨6, 695, 4, 5, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05352. -/
noncomputable def v05352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 139 ⟨6, 695, 4, 5, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05353. -/
noncomputable def v05353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 140 ⟨6, 695, 4, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05354. -/
noncomputable def v05354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 141 ⟨6, 695, 4, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05355. -/
noncomputable def v05355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 142 ⟨6, 695, 4, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05356. -/
noncomputable def v05356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 143 ⟨6, 695, 4, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05357. -/
noncomputable def v05357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 144 ⟨6, 695, 4, 7, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05358. -/
noncomputable def v05358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 145 ⟨6, 695, 4, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05359. -/
noncomputable def v05359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 146 ⟨6, 695, 4, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05360. -/
noncomputable def v05360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 147 ⟨6, 695, 4, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05361. -/
noncomputable def v05361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 148 ⟨6, 695, 4, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05362. -/
noncomputable def v05362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 149 ⟨6, 695, 4, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05363. -/
noncomputable def v05363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 150 ⟨6, 695, 4, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05364. -/
noncomputable def v05364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 151 ⟨6, 695, 4, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05365. -/
noncomputable def v05365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 152 ⟨6, 695, 4, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05366. -/
noncomputable def v05366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 153 ⟨6, 695, 4, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05367. -/
noncomputable def v05367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 154 ⟨6, 695, 5, 5, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05368. -/
noncomputable def v05368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 155 ⟨6, 695, 5, 5, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05369. -/
noncomputable def v05369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 156 ⟨6, 695, 5, 5, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05370. -/
noncomputable def v05370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 157 ⟨6, 695, 5, 5, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05371. -/
noncomputable def v05371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 158 ⟨6, 695, 5, 5, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05372. -/
noncomputable def v05372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 159 ⟨6, 695, 5, 5, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05373. -/
noncomputable def v05373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 160 ⟨6, 695, 5, 5, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05374. -/
noncomputable def v05374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 161 ⟨6, 695, 5, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05375. -/
noncomputable def v05375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 162 ⟨6, 695, 5, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05376. -/
noncomputable def v05376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 163 ⟨6, 695, 5, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05377. -/
noncomputable def v05377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 164 ⟨6, 695, 5, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05378. -/
noncomputable def v05378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 165 ⟨6, 695, 5, 7, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05379. -/
noncomputable def v05379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 166 ⟨6, 695, 5, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05380. -/
noncomputable def v05380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 167 ⟨6, 695, 5, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05381. -/
noncomputable def v05381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 168 ⟨6, 695, 5, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05382. -/
noncomputable def v05382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 169 ⟨6, 695, 5, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05383. -/
noncomputable def v05383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 170 ⟨6, 695, 5, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05384. -/
noncomputable def v05384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 171 ⟨6, 695, 5, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05385. -/
noncomputable def v05385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 172 ⟨6, 695, 5, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05386. -/
noncomputable def v05386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 173 ⟨6, 695, 5, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05387. -/
noncomputable def v05387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 174 ⟨6, 695, 5, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05388. -/
noncomputable def v05388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 175 ⟨6, 695, 7, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05389. -/
noncomputable def v05389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 176 ⟨6, 695, 7, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05390. -/
noncomputable def v05390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 177 ⟨6, 695, 7, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05391. -/
noncomputable def v05391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 178 ⟨6, 695, 7, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05392. -/
noncomputable def v05392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 179 ⟨6, 695, 7, 7, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05393. -/
noncomputable def v05393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 180 ⟨6, 695, 7, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05394. -/
noncomputable def v05394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 181 ⟨6, 695, 7, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05395. -/
noncomputable def v05395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 182 ⟨6, 695, 7, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05396. -/
noncomputable def v05396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 183 ⟨6, 695, 7, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05397. -/
noncomputable def v05397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 184 ⟨6, 695, 7, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05398. -/
noncomputable def v05398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 185 ⟨6, 695, 7, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05399. -/
noncomputable def v05399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 186 ⟨6, 695, 7, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05400. -/
noncomputable def v05400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 187 ⟨6, 695, 7, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05401. -/
noncomputable def v05401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 188 ⟨6, 695, 7, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05402. -/
noncomputable def v05402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 189 ⟨6, 695, 9, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05403. -/
noncomputable def v05403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 190 ⟨6, 695, 9, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05404. -/
noncomputable def v05404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 191 ⟨6, 695, 9, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05405. -/
noncomputable def v05405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 192 ⟨6, 695, 9, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05406. -/
noncomputable def v05406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 193 ⟨6, 695, 9, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05407. -/
noncomputable def v05407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 194 ⟨6, 695, 9, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05408. -/
noncomputable def v05408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys695
    EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid 195 ⟨6, 695, 9, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05409. -/
noncomputable def v05409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 0 ⟨6, 700, 2, 2, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05410. -/
noncomputable def v05410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 1 ⟨6, 700, 2, 2, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05411. -/
noncomputable def v05411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 2 ⟨6, 700, 2, 2, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05412. -/
noncomputable def v05412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 3 ⟨6, 700, 2, 2, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05413. -/
noncomputable def v05413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 4 ⟨6, 700, 2, 2, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05414. -/
noncomputable def v05414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 5 ⟨6, 700, 2, 2, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05415. -/
noncomputable def v05415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 6 ⟨6, 700, 2, 2, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05416. -/
noncomputable def v05416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 7 ⟨6, 700, 2, 3, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05417. -/
noncomputable def v05417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 8 ⟨6, 700, 2, 3, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05418. -/
noncomputable def v05418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 9 ⟨6, 700, 2, 3, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05419. -/
noncomputable def v05419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 10 ⟨6, 700, 2, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05420. -/
noncomputable def v05420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 11 ⟨6, 700, 2, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05421. -/
noncomputable def v05421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 12 ⟨6, 700, 2, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05422. -/
noncomputable def v05422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 13 ⟨6, 700, 2, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05423. -/
noncomputable def v05423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 14 ⟨6, 700, 2, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05424. -/
noncomputable def v05424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 15 ⟨6, 700, 2, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05425. -/
noncomputable def v05425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 16 ⟨6, 700, 2, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05426. -/
noncomputable def v05426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 17 ⟨6, 700, 2, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05427. -/
noncomputable def v05427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 18 ⟨6, 700, 2, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05428. -/
noncomputable def v05428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 19 ⟨6, 700, 2, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05429. -/
noncomputable def v05429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 20 ⟨6, 700, 2, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05430. -/
noncomputable def v05430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 21 ⟨6, 700, 2, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05431. -/
noncomputable def v05431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 22 ⟨6, 700, 2, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05432. -/
noncomputable def v05432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 23 ⟨6, 700, 2, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05433. -/
noncomputable def v05433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 24 ⟨6, 700, 2, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05434. -/
noncomputable def v05434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 25 ⟨6, 700, 2, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05435. -/
noncomputable def v05435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 26 ⟨6, 700, 2, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05436. -/
noncomputable def v05436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 27 ⟨6, 700, 2, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05437. -/
noncomputable def v05437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 28 ⟨6, 700, 2, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05438. -/
noncomputable def v05438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 29 ⟨6, 700, 2, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05439. -/
noncomputable def v05439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 30 ⟨6, 700, 2, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05440. -/
noncomputable def v05440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 31 ⟨6, 700, 2, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05441. -/
noncomputable def v05441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 32 ⟨6, 700, 2, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05442. -/
noncomputable def v05442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 33 ⟨6, 700, 2, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05443. -/
noncomputable def v05443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 34 ⟨6, 700, 2, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05444. -/
noncomputable def v05444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 35 ⟨6, 700, 2, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05445. -/
noncomputable def v05445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 36 ⟨6, 700, 2, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05446. -/
noncomputable def v05446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 37 ⟨6, 700, 2, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05447. -/
noncomputable def v05447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 38 ⟨6, 700, 2, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05448. -/
noncomputable def v05448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 39 ⟨6, 700, 2, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05449. -/
noncomputable def v05449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 40 ⟨6, 700, 4, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05450. -/
noncomputable def v05450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 41 ⟨6, 700, 4, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05451. -/
noncomputable def v05451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 42 ⟨6, 700, 4, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05452. -/
noncomputable def v05452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 43 ⟨6, 700, 4, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05453. -/
noncomputable def v05453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 44 ⟨6, 700, 4, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05454. -/
noncomputable def v05454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 45 ⟨6, 700, 4, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05455. -/
noncomputable def v05455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 46 ⟨6, 700, 4, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05456. -/
noncomputable def v05456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 47 ⟨6, 700, 4, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05457. -/
noncomputable def v05457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 48 ⟨6, 700, 4, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05458. -/
noncomputable def v05458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 49 ⟨6, 700, 4, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05459. -/
noncomputable def v05459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 50 ⟨6, 700, 4, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05460. -/
noncomputable def v05460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 51 ⟨6, 700, 4, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05461. -/
noncomputable def v05461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 52 ⟨6, 700, 4, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05462. -/
noncomputable def v05462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 53 ⟨6, 700, 4, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05463. -/
noncomputable def v05463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 54 ⟨6, 700, 4, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05464. -/
noncomputable def v05464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 55 ⟨6, 700, 4, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05465. -/
noncomputable def v05465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 56 ⟨6, 700, 4, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05466. -/
noncomputable def v05466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 57 ⟨6, 700, 5, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05467. -/
noncomputable def v05467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 58 ⟨6, 700, 5, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05468. -/
noncomputable def v05468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 59 ⟨6, 700, 5, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05469. -/
noncomputable def v05469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 60 ⟨6, 700, 5, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05470. -/
noncomputable def v05470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 61 ⟨6, 700, 5, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05471. -/
noncomputable def v05471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 62 ⟨6, 700, 5, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05472. -/
noncomputable def v05472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 63 ⟨6, 700, 5, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05473. -/
noncomputable def v05473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 64 ⟨6, 700, 5, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05474. -/
noncomputable def v05474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 65 ⟨6, 700, 5, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05475. -/
noncomputable def v05475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 66 ⟨6, 700, 5, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05476. -/
noncomputable def v05476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 67 ⟨6, 700, 5, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05477. -/
noncomputable def v05477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 68 ⟨6, 700, 5, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05478. -/
noncomputable def v05478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 69 ⟨6, 700, 7, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05479. -/
noncomputable def v05479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 70 ⟨6, 700, 7, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05480. -/
noncomputable def v05480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 71 ⟨6, 700, 7, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05481. -/
noncomputable def v05481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 72 ⟨6, 700, 7, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05482. -/
noncomputable def v05482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 73 ⟨6, 700, 7, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05483. -/
noncomputable def v05483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 74 ⟨6, 700, 7, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05484. -/
noncomputable def v05484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 75 ⟨6, 700, 7, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05485. -/
noncomputable def v05485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 76 ⟨6, 700, 7, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05486. -/
noncomputable def v05486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 77 ⟨6, 700, 7, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05487. -/
noncomputable def v05487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 78 ⟨6, 700, 7, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05488. -/
noncomputable def v05488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 79 ⟨6, 700, 7, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05489. -/
noncomputable def v05489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys700
    EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid 80 ⟨6, 700, 7, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05490. -/
noncomputable def v05490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 0 ⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05491. -/
noncomputable def v05491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 1 ⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05492. -/
noncomputable def v05492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 2 ⟨6, 701, 0, 0, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05493. -/
noncomputable def v05493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 3 ⟨6, 701, 0, 0, #[0, 0, 0, 1, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05494. -/
noncomputable def v05494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 4 ⟨6, 701, 0, 0, #[0, 0, 1, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05495. -/
noncomputable def v05495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 5 ⟨6, 701, 0, 0, #[0, 1, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05496. -/
noncomputable def v05496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 6 ⟨6, 701, 0, 0, #[1, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05497. -/
noncomputable def v05497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 7 ⟨6, 701, 0, 2, #[0, 0, 0, 0, 0, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05498. -/
noncomputable def v05498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 8 ⟨6, 701, 0, 2, #[0, 0, 0, 0, 0, 1]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05499. -/
noncomputable def v05499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 9 ⟨6, 701, 0, 2, #[0, 0, 0, 0, 1, 0]⟩
    rfl
/-- The verified pattern and serialization equality for canonical key entry 05500. -/
noncomputable def v05500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 10 ⟨6, 701, 0, 2, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05501. -/
noncomputable def v05501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 11 ⟨6, 701, 0, 2, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05502. -/
noncomputable def v05502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 12 ⟨6, 701, 0, 2, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05503. -/
noncomputable def v05503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 13 ⟨6, 701, 0, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05504. -/
noncomputable def v05504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 14 ⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05505. -/
noncomputable def v05505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 15 ⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05506. -/
noncomputable def v05506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 16 ⟨6, 701, 0, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05507. -/
noncomputable def v05507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 17 ⟨6, 701, 0, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05508. -/
noncomputable def v05508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 18 ⟨6, 701, 0, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05509. -/
noncomputable def v05509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 19 ⟨6, 701, 0, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05510. -/
noncomputable def v05510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 20 ⟨6, 701, 0, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05511. -/
noncomputable def v05511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 21 ⟨6, 701, 0, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05512. -/
noncomputable def v05512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 22 ⟨6, 701, 0, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05513. -/
noncomputable def v05513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 23 ⟨6, 701, 0, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05514. -/
noncomputable def v05514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 24 ⟨6, 701, 0, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05515. -/
noncomputable def v05515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 25 ⟨6, 701, 0, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05516. -/
noncomputable def v05516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 26 ⟨6, 701, 0, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05517. -/
noncomputable def v05517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 27 ⟨6, 701, 0, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05518. -/
noncomputable def v05518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 28 ⟨6, 701, 0, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05519. -/
noncomputable def v05519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 29 ⟨6, 701, 0, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05520. -/
noncomputable def v05520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 30 ⟨6, 701, 0, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05521. -/
noncomputable def v05521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 31 ⟨6, 701, 0, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05522. -/
noncomputable def v05522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 32 ⟨6, 701, 0, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05523. -/
noncomputable def v05523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 33 ⟨6, 701, 0, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05524. -/
noncomputable def v05524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 34 ⟨6, 701, 0, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05525. -/
noncomputable def v05525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 35 ⟨6, 701, 0, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05526. -/
noncomputable def v05526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 36 ⟨6, 701, 0, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05527. -/
noncomputable def v05527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 37 ⟨6, 701, 0, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05528. -/
noncomputable def v05528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 38 ⟨6, 701, 0, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05529. -/
noncomputable def v05529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 39 ⟨6, 701, 0, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05530. -/
noncomputable def v05530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 40 ⟨6, 701, 0, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05531. -/
noncomputable def v05531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 41 ⟨6, 701, 0, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05532. -/
noncomputable def v05532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 42 ⟨6, 701, 0, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05533. -/
noncomputable def v05533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 43 ⟨6, 701, 0, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05534. -/
noncomputable def v05534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 44 ⟨6, 701, 0, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05535. -/
noncomputable def v05535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 45 ⟨6, 701, 0, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05536. -/
noncomputable def v05536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 46 ⟨6, 701, 0, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05537. -/
noncomputable def v05537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 47 ⟨6, 701, 0, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05538. -/
noncomputable def v05538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 48 ⟨6, 701, 0, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05539. -/
noncomputable def v05539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 49 ⟨6, 701, 2, 2, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05540. -/
noncomputable def v05540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 50 ⟨6, 701, 2, 2, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05541. -/
noncomputable def v05541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 51 ⟨6, 701, 2, 2, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05542. -/
noncomputable def v05542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 52 ⟨6, 701, 2, 2, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05543. -/
noncomputable def v05543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 53 ⟨6, 701, 2, 2, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05544. -/
noncomputable def v05544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 54 ⟨6, 701, 2, 2, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05545. -/
noncomputable def v05545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 55 ⟨6, 701, 2, 2, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05546. -/
noncomputable def v05546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 56 ⟨6, 701, 2, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05547. -/
noncomputable def v05547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 57 ⟨6, 701, 2, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05548. -/
noncomputable def v05548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 58 ⟨6, 701, 2, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05549. -/
noncomputable def v05549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 59 ⟨6, 701, 2, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05550. -/
noncomputable def v05550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 60 ⟨6, 701, 2, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05551. -/
noncomputable def v05551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 61 ⟨6, 701, 2, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05552. -/
noncomputable def v05552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 62 ⟨6, 701, 2, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05553. -/
noncomputable def v05553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 63 ⟨6, 701, 2, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05554. -/
noncomputable def v05554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 64 ⟨6, 701, 2, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05555. -/
noncomputable def v05555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 65 ⟨6, 701, 2, 4, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05556. -/
noncomputable def v05556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 66 ⟨6, 701, 2, 4, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05557. -/
noncomputable def v05557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 67 ⟨6, 701, 2, 4, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05558. -/
noncomputable def v05558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 68 ⟨6, 701, 2, 4, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05559. -/
noncomputable def v05559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 69 ⟨6, 701, 2, 4, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05560. -/
noncomputable def v05560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 70 ⟨6, 701, 2, 5, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05561. -/
noncomputable def v05561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 71 ⟨6, 701, 2, 5, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05562. -/
noncomputable def v05562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 72 ⟨6, 701, 2, 5, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05563. -/
noncomputable def v05563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 73 ⟨6, 701, 2, 5, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05564. -/
noncomputable def v05564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 74 ⟨6, 701, 2, 5, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05565. -/
noncomputable def v05565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 75 ⟨6, 701, 2, 5, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05566. -/
noncomputable def v05566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 76 ⟨6, 701, 2, 5, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05567. -/
noncomputable def v05567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 77 ⟨6, 701, 2, 7, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05568. -/
noncomputable def v05568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 78 ⟨6, 701, 2, 7, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05569. -/
noncomputable def v05569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 79 ⟨6, 701, 2, 7, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05570. -/
noncomputable def v05570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 80 ⟨6, 701, 2, 7, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05571. -/
noncomputable def v05571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 81 ⟨6, 701, 2, 7, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05572. -/
noncomputable def v05572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 82 ⟨6, 701, 2, 7, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05573. -/
noncomputable def v05573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 83 ⟨6, 701, 2, 7, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05574. -/
noncomputable def v05574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 84 ⟨6, 701, 2, 9, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05575. -/
noncomputable def v05575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 85 ⟨6, 701, 2, 9, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05576. -/
noncomputable def v05576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 86 ⟨6, 701, 2, 9, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05577. -/
noncomputable def v05577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 87 ⟨6, 701, 2, 9, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05578. -/
noncomputable def v05578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 88 ⟨6, 701, 2, 9, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05579. -/
noncomputable def v05579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 89 ⟨6, 701, 2, 9, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05580. -/
noncomputable def v05580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 90 ⟨6, 701, 2, 9, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05581. -/
noncomputable def v05581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 91 ⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05582. -/
noncomputable def v05582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 92 ⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05583. -/
noncomputable def v05583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 93 ⟨6, 701, 3, 3, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05584. -/
noncomputable def v05584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 94 ⟨6, 701, 3, 3, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05585. -/
noncomputable def v05585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 95 ⟨6, 701, 3, 3, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05586. -/
noncomputable def v05586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 96 ⟨6, 701, 3, 3, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05587. -/
noncomputable def v05587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 97 ⟨6, 701, 3, 3, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05588. -/
noncomputable def v05588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 98 ⟨6, 701, 3, 4, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05589. -/
noncomputable def v05589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 99 ⟨6, 701, 3, 4, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05590. -/
noncomputable def v05590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 100 ⟨6, 701, 3, 4, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05591. -/
noncomputable def v05591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 101 ⟨6, 701, 3, 4, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05592. -/
noncomputable def v05592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 102 ⟨6, 701, 3, 4, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05593. -/
noncomputable def v05593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 103 ⟨6, 701, 3, 4, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05594. -/
noncomputable def v05594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 104 ⟨6, 701, 3, 4, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05595. -/
noncomputable def v05595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 105 ⟨6, 701, 3, 5, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05596. -/
noncomputable def v05596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 106 ⟨6, 701, 3, 5, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05597. -/
noncomputable def v05597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 107 ⟨6, 701, 3, 5, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05598. -/
noncomputable def v05598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 108 ⟨6, 701, 3, 5, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05599. -/
noncomputable def v05599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 109 ⟨6, 701, 3, 5, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05600. -/
noncomputable def v05600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 110 ⟨6, 701, 3, 5, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05601. -/
noncomputable def v05601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 111 ⟨6, 701, 3, 5, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05602. -/
noncomputable def v05602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 112 ⟨6, 701, 3, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05603. -/
noncomputable def v05603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 113 ⟨6, 701, 3, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05604. -/
noncomputable def v05604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 114 ⟨6, 701, 3, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05605. -/
noncomputable def v05605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 115 ⟨6, 701, 3, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05606. -/
noncomputable def v05606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 116 ⟨6, 701, 3, 7, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05607. -/
noncomputable def v05607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 117 ⟨6, 701, 3, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05608. -/
noncomputable def v05608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 118 ⟨6, 701, 3, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05609. -/
noncomputable def v05609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 119 ⟨6, 701, 3, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05610. -/
noncomputable def v05610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 120 ⟨6, 701, 3, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05611. -/
noncomputable def v05611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 121 ⟨6, 701, 3, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05612. -/
noncomputable def v05612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 122 ⟨6, 701, 3, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05613. -/
noncomputable def v05613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 123 ⟨6, 701, 3, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05614. -/
noncomputable def v05614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 124 ⟨6, 701, 3, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05615. -/
noncomputable def v05615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 125 ⟨6, 701, 3, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05616. -/
noncomputable def v05616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 126 ⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05617. -/
noncomputable def v05617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 127 ⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05618. -/
noncomputable def v05618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 128 ⟨6, 701, 4, 4, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05619. -/
noncomputable def v05619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 129 ⟨6, 701, 4, 4, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05620. -/
noncomputable def v05620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 130 ⟨6, 701, 4, 4, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05621. -/
noncomputable def v05621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 131 ⟨6, 701, 4, 4, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05622. -/
noncomputable def v05622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 132 ⟨6, 701, 4, 4, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05623. -/
noncomputable def v05623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 133 ⟨6, 701, 4, 5, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05624. -/
noncomputable def v05624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 134 ⟨6, 701, 4, 5, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05625. -/
noncomputable def v05625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 135 ⟨6, 701, 4, 5, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05626. -/
noncomputable def v05626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 136 ⟨6, 701, 4, 5, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05627. -/
noncomputable def v05627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 137 ⟨6, 701, 4, 5, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05628. -/
noncomputable def v05628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 138 ⟨6, 701, 4, 5, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05629. -/
noncomputable def v05629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 139 ⟨6, 701, 4, 5, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05630. -/
noncomputable def v05630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 140 ⟨6, 701, 4, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05631. -/
noncomputable def v05631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 141 ⟨6, 701, 4, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05632. -/
noncomputable def v05632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 142 ⟨6, 701, 4, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05633. -/
noncomputable def v05633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 143 ⟨6, 701, 4, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05634. -/
noncomputable def v05634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 144 ⟨6, 701, 4, 7, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05635. -/
noncomputable def v05635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 145 ⟨6, 701, 4, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05636. -/
noncomputable def v05636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 146 ⟨6, 701, 4, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05637. -/
noncomputable def v05637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 147 ⟨6, 701, 4, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05638. -/
noncomputable def v05638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 148 ⟨6, 701, 4, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05639. -/
noncomputable def v05639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 149 ⟨6, 701, 4, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05640. -/
noncomputable def v05640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 150 ⟨6, 701, 4, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05641. -/
noncomputable def v05641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 151 ⟨6, 701, 4, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05642. -/
noncomputable def v05642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 152 ⟨6, 701, 4, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05643. -/
noncomputable def v05643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 153 ⟨6, 701, 4, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05644. -/
noncomputable def v05644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 154 ⟨6, 701, 5, 5, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05645. -/
noncomputable def v05645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 155 ⟨6, 701, 5, 5, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05646. -/
noncomputable def v05646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 156 ⟨6, 701, 5, 5, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05647. -/
noncomputable def v05647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 157 ⟨6, 701, 5, 5, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05648. -/
noncomputable def v05648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 158 ⟨6, 701, 5, 5, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05649. -/
noncomputable def v05649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 159 ⟨6, 701, 5, 5, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05650. -/
noncomputable def v05650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 160 ⟨6, 701, 5, 5, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05651. -/
noncomputable def v05651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 161 ⟨6, 701, 5, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05652. -/
noncomputable def v05652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 162 ⟨6, 701, 5, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05653. -/
noncomputable def v05653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 163 ⟨6, 701, 5, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05654. -/
noncomputable def v05654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 164 ⟨6, 701, 5, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05655. -/
noncomputable def v05655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 165 ⟨6, 701, 5, 7, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05656. -/
noncomputable def v05656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 166 ⟨6, 701, 5, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05657. -/
noncomputable def v05657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 167 ⟨6, 701, 5, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05658. -/
noncomputable def v05658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 168 ⟨6, 701, 5, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05659. -/
noncomputable def v05659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 169 ⟨6, 701, 5, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05660. -/
noncomputable def v05660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 170 ⟨6, 701, 5, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05661. -/
noncomputable def v05661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 171 ⟨6, 701, 5, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05662. -/
noncomputable def v05662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 172 ⟨6, 701, 5, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05663. -/
noncomputable def v05663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 173 ⟨6, 701, 5, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05664. -/
noncomputable def v05664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 174 ⟨6, 701, 5, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05665. -/
noncomputable def v05665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 175 ⟨6, 701, 7, 7, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05666. -/
noncomputable def v05666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 176 ⟨6, 701, 7, 7, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05667. -/
noncomputable def v05667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 177 ⟨6, 701, 7, 7, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05668. -/
noncomputable def v05668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 178 ⟨6, 701, 7, 7, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05669. -/
noncomputable def v05669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 179 ⟨6, 701, 7, 7, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05670. -/
noncomputable def v05670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 180 ⟨6, 701, 7, 7, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05671. -/
noncomputable def v05671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 181 ⟨6, 701, 7, 7, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05672. -/
noncomputable def v05672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 182 ⟨6, 701, 7, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05673. -/
noncomputable def v05673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 183 ⟨6, 701, 7, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05674. -/
noncomputable def v05674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 184 ⟨6, 701, 7, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05675. -/
noncomputable def v05675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 185 ⟨6, 701, 7, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05676. -/
noncomputable def v05676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 186 ⟨6, 701, 7, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05677. -/
noncomputable def v05677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 187 ⟨6, 701, 7, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05678. -/
noncomputable def v05678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 188 ⟨6, 701, 7, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05679. -/
noncomputable def v05679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 189 ⟨6, 701, 9, 9, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05680. -/
noncomputable def v05680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 190 ⟨6, 701, 9, 9, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05681. -/
noncomputable def v05681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 191 ⟨6, 701, 9, 9, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05682. -/
noncomputable def v05682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 192 ⟨6, 701, 9, 9, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05683. -/
noncomputable def v05683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 193 ⟨6, 701, 9, 9, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05684. -/
noncomputable def v05684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 194 ⟨6, 701, 9, 9, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 05685. -/
noncomputable def v05685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys701
    EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid 195 ⟨6, 701, 9, 9, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
end EN.Certificate.SharedKeys
