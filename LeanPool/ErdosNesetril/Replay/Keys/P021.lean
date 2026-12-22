/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The verified pattern and serialization equality for canonical key entry 11076. -/
noncomputable def v11076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 0 ⟨6, 2014, 1, 1, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11077. -/
noncomputable def v11077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 1 ⟨6, 2014, 1, 1, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11078. -/
noncomputable def v11078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 2 ⟨6, 2014, 1, 1, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11079. -/
noncomputable def v11079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 3 ⟨6, 2014, 1, 1, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11080. -/
noncomputable def v11080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 4 ⟨6, 2014, 1, 1, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11081. -/
noncomputable def v11081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 5 ⟨6, 2014, 1, 1, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11082. -/
noncomputable def v11082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 6 ⟨6, 2014, 1, 2, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11083. -/
noncomputable def v11083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 7 ⟨6, 2014, 1, 2, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11084. -/
noncomputable def v11084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 8 ⟨6, 2014, 1, 2, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11085. -/
noncomputable def v11085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 9 ⟨6, 2014, 1, 2, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11086. -/
noncomputable def v11086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 10 ⟨6, 2014, 1, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11087. -/
noncomputable def v11087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 11 ⟨6, 2014, 1, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11088. -/
noncomputable def v11088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 12 ⟨6, 2014, 1, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11089. -/
noncomputable def v11089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 13 ⟨6, 2014, 1, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11090. -/
noncomputable def v11090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 14 ⟨6, 2014, 1, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11091. -/
noncomputable def v11091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 15 ⟨6, 2014, 1, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11092. -/
noncomputable def v11092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 16 ⟨6, 2014, 1, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11093. -/
noncomputable def v11093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 17 ⟨6, 2014, 1, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11094. -/
noncomputable def v11094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 18 ⟨6, 2014, 1, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11095. -/
noncomputable def v11095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 19 ⟨6, 2014, 1, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11096. -/
noncomputable def v11096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 20 ⟨6, 2014, 1, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11097. -/
noncomputable def v11097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 21 ⟨6, 2014, 1, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11098. -/
noncomputable def v11098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 22 ⟨6, 2014, 1, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11099. -/
noncomputable def v11099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 23 ⟨6, 2014, 1, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11100. -/
noncomputable def v11100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 24 ⟨6, 2014, 1, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11101. -/
noncomputable def v11101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 25 ⟨6, 2014, 1, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11102. -/
noncomputable def v11102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 26 ⟨6, 2014, 1, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11103. -/
noncomputable def v11103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 27 ⟨6, 2014, 1, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11104. -/
noncomputable def v11104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 28 ⟨6, 2014, 1, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11105. -/
noncomputable def v11105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 29 ⟨6, 2014, 1, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11106. -/
noncomputable def v11106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 30 ⟨6, 2014, 1, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11107. -/
noncomputable def v11107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 31 ⟨6, 2014, 1, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11108. -/
noncomputable def v11108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 32 ⟨6, 2014, 1, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11109. -/
noncomputable def v11109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 33 ⟨6, 2014, 1, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11110. -/
noncomputable def v11110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 34 ⟨6, 2014, 1, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11111. -/
noncomputable def v11111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 35 ⟨6, 2014, 1, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11112. -/
noncomputable def v11112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 36 ⟨6, 2014, 1, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11113. -/
noncomputable def v11113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 37 ⟨6, 2014, 1, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11114. -/
noncomputable def v11114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 38 ⟨6, 2014, 1, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11115. -/
noncomputable def v11115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 39 ⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11116. -/
noncomputable def v11116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 40 ⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11117. -/
noncomputable def v11117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 41 ⟨6, 2014, 2, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11118. -/
noncomputable def v11118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 42 ⟨6, 2014, 2, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11119. -/
noncomputable def v11119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 43 ⟨6, 2014, 2, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11120. -/
noncomputable def v11120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 44 ⟨6, 2014, 2, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11121. -/
noncomputable def v11121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 45 ⟨6, 2014, 2, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11122. -/
noncomputable def v11122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 46 ⟨6, 2014, 2, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11123. -/
noncomputable def v11123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 47 ⟨6, 2014, 2, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11124. -/
noncomputable def v11124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 48 ⟨6, 2014, 2, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11125. -/
noncomputable def v11125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 49 ⟨6, 2014, 2, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11126. -/
noncomputable def v11126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 50 ⟨6, 2014, 2, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11127. -/
noncomputable def v11127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 51 ⟨6, 2014, 2, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11128. -/
noncomputable def v11128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 52 ⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11129. -/
noncomputable def v11129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 53 ⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11130. -/
noncomputable def v11130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 54 ⟨6, 2014, 2, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11131. -/
noncomputable def v11131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 55 ⟨6, 2014, 2, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11132. -/
noncomputable def v11132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 56 ⟨6, 2014, 2, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11133. -/
noncomputable def v11133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 57 ⟨6, 2014, 2, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11134. -/
noncomputable def v11134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 58 ⟨6, 2014, 2, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11135. -/
noncomputable def v11135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 59 ⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11136. -/
noncomputable def v11136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 60 ⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11137. -/
noncomputable def v11137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 61 ⟨6, 2014, 2, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11138. -/
noncomputable def v11138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 62 ⟨6, 2014, 2, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11139. -/
noncomputable def v11139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 63 ⟨6, 2014, 2, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11140. -/
noncomputable def v11140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 64 ⟨6, 2014, 2, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11141. -/
noncomputable def v11141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 65 ⟨6, 2014, 2, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11142. -/
noncomputable def v11142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 66 ⟨6, 2014, 2, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11143. -/
noncomputable def v11143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 67 ⟨6, 2014, 2, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11144. -/
noncomputable def v11144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 68 ⟨6, 2014, 2, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11145. -/
noncomputable def v11145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 69 ⟨6, 2014, 2, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11146. -/
noncomputable def v11146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 70 ⟨6, 2014, 2, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11147. -/
noncomputable def v11147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 71 ⟨6, 2014, 2, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11148. -/
noncomputable def v11148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 72 ⟨6, 2014, 2, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11149. -/
noncomputable def v11149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 73 ⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11150. -/
noncomputable def v11150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 74 ⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11151. -/
noncomputable def v11151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 75 ⟨6, 2014, 2, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11152. -/
noncomputable def v11152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 76 ⟨6, 2014, 2, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11153. -/
noncomputable def v11153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 77 ⟨6, 2014, 2, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11154. -/
noncomputable def v11154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 78 ⟨6, 2014, 2, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11155. -/
noncomputable def v11155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 79 ⟨6, 2014, 2, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11156. -/
noncomputable def v11156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 80 ⟨6, 2014, 2, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11157. -/
noncomputable def v11157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 81 ⟨6, 2014, 2, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11158. -/
noncomputable def v11158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 82 ⟨6, 2014, 2, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11159. -/
noncomputable def v11159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 83 ⟨6, 2014, 2, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11160. -/
noncomputable def v11160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 84 ⟨6, 2014, 2, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11161. -/
noncomputable def v11161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 85 ⟨6, 2014, 2, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11162. -/
noncomputable def v11162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 86 ⟨6, 2014, 2, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11163. -/
noncomputable def v11163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 87 ⟨6, 2014, 2, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11164. -/
noncomputable def v11164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 88 ⟨6, 2014, 2, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11165. -/
noncomputable def v11165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 89 ⟨6, 2014, 2, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11166. -/
noncomputable def v11166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 90 ⟨6, 2014, 2, 10, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11167. -/
noncomputable def v11167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 91 ⟨6, 2014, 2, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11168. -/
noncomputable def v11168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 92 ⟨6, 2014, 2, 10, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11169. -/
noncomputable def v11169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 93 ⟨6, 2014, 2, 10, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11170. -/
noncomputable def v11170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 94 ⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11171. -/
noncomputable def v11171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 95 ⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11172. -/
noncomputable def v11172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 96 ⟨6, 2014, 4, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11173. -/
noncomputable def v11173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 97 ⟨6, 2014, 4, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11174. -/
noncomputable def v11174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 98 ⟨6, 2014, 4, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11175. -/
noncomputable def v11175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 99 ⟨6, 2014, 4, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11176. -/
noncomputable def v11176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 100 ⟨6, 2014, 4, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11177. -/
noncomputable def v11177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 101 ⟨6, 2014, 4, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11178. -/
noncomputable def v11178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 102 ⟨6, 2014, 4, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11179. -/
noncomputable def v11179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 103 ⟨6, 2014, 4, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11180. -/
noncomputable def v11180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 104 ⟨6, 2014, 4, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11181. -/
noncomputable def v11181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 105 ⟨6, 2014, 4, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11182. -/
noncomputable def v11182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 106 ⟨6, 2014, 4, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11183. -/
noncomputable def v11183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 107 ⟨6, 2014, 4, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11184. -/
noncomputable def v11184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 108 ⟨6, 2014, 4, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11185. -/
noncomputable def v11185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 109 ⟨6, 2014, 4, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11186. -/
noncomputable def v11186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 110 ⟨6, 2014, 4, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11187. -/
noncomputable def v11187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 111 ⟨6, 2014, 4, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11188. -/
noncomputable def v11188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 112 ⟨6, 2014, 4, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11189. -/
noncomputable def v11189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 113 ⟨6, 2014, 4, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11190. -/
noncomputable def v11190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 114 ⟨6, 2014, 4, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11191. -/
noncomputable def v11191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 115 ⟨6, 2014, 4, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11192. -/
noncomputable def v11192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 116 ⟨6, 2014, 4, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11193. -/
noncomputable def v11193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 117 ⟨6, 2014, 4, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11194. -/
noncomputable def v11194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 118 ⟨6, 2014, 4, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11195. -/
noncomputable def v11195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 119 ⟨6, 2014, 4, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11196. -/
noncomputable def v11196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 120 ⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11197. -/
noncomputable def v11197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 121 ⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11198. -/
noncomputable def v11198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 122 ⟨6, 2014, 6, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11199. -/
noncomputable def v11199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 123 ⟨6, 2014, 6, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11200. -/
noncomputable def v11200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 124 ⟨6, 2014, 6, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11201. -/
noncomputable def v11201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 125 ⟨6, 2014, 6, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11202. -/
noncomputable def v11202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 126 ⟨6, 2014, 6, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11203. -/
noncomputable def v11203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 127 ⟨6, 2014, 6, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11204. -/
noncomputable def v11204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 128 ⟨6, 2014, 6, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11205. -/
noncomputable def v11205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 129 ⟨6, 2014, 6, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11206. -/
noncomputable def v11206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 130 ⟨6, 2014, 6, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11207. -/
noncomputable def v11207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 131 ⟨6, 2014, 6, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11208. -/
noncomputable def v11208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 132 ⟨6, 2014, 6, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11209. -/
noncomputable def v11209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 133 ⟨6, 2014, 6, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11210. -/
noncomputable def v11210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 134 ⟨6, 2014, 6, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11211. -/
noncomputable def v11211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 135 ⟨6, 2014, 6, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11212. -/
noncomputable def v11212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 136 ⟨6, 2014, 6, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11213. -/
noncomputable def v11213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 137 ⟨6, 2014, 6, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11214. -/
noncomputable def v11214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 138 ⟨6, 2014, 6, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11215. -/
noncomputable def v11215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 139 ⟨6, 2014, 6, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11216. -/
noncomputable def v11216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 140 ⟨6, 2014, 6, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11217. -/
noncomputable def v11217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 141 ⟨6, 2014, 6, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11218. -/
noncomputable def v11218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 142 ⟨6, 2014, 6, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11219. -/
noncomputable def v11219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 143 ⟨6, 2014, 6, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11220. -/
noncomputable def v11220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 144 ⟨6, 2014, 6, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11221. -/
noncomputable def v11221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 145 ⟨6, 2014, 6, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11222. -/
noncomputable def v11222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 146 ⟨6, 2014, 6, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11223. -/
noncomputable def v11223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 147 ⟨6, 2014, 6, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11224. -/
noncomputable def v11224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 148 ⟨6, 2014, 6, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11225. -/
noncomputable def v11225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 149 ⟨6, 2014, 6, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11226. -/
noncomputable def v11226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 150 ⟨6, 2014, 6, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11227. -/
noncomputable def v11227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 151 ⟨6, 2014, 6, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11228. -/
noncomputable def v11228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 152 ⟨6, 2014, 6, 10, #[0, 1, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11229. -/
noncomputable def v11229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 153 ⟨6, 2014, 6, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11230. -/
noncomputable def v11230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 154 ⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11231. -/
noncomputable def v11231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 155 ⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11232. -/
noncomputable def v11232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 156 ⟨6, 2014, 8, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11233. -/
noncomputable def v11233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 157 ⟨6, 2014, 8, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11234. -/
noncomputable def v11234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 158 ⟨6, 2014, 8, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11235. -/
noncomputable def v11235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 159 ⟨6, 2014, 8, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11236. -/
noncomputable def v11236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 160 ⟨6, 2014, 8, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11237. -/
noncomputable def v11237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 161 ⟨6, 2014, 8, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11238. -/
noncomputable def v11238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 162 ⟨6, 2014, 8, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11239. -/
noncomputable def v11239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 163 ⟨6, 2014, 8, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11240. -/
noncomputable def v11240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 164 ⟨6, 2014, 8, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11241. -/
noncomputable def v11241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 165 ⟨6, 2014, 8, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11242. -/
noncomputable def v11242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 166 ⟨6, 2014, 8, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11243. -/
noncomputable def v11243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 167 ⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11244. -/
noncomputable def v11244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 168 ⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11245. -/
noncomputable def v11245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 169 ⟨6, 2014, 9, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11246. -/
noncomputable def v11246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 170 ⟨6, 2014, 9, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11247. -/
noncomputable def v11247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 171 ⟨6, 2014, 9, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11248. -/
noncomputable def v11248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 172 ⟨6, 2014, 9, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11249. -/
noncomputable def v11249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 173 ⟨6, 2014, 9, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11250. -/
noncomputable def v11250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 174 ⟨6, 2014, 9, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11251. -/
noncomputable def v11251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 175 ⟨6, 2014, 9, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11252. -/
noncomputable def v11252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 176 ⟨6, 2014, 9, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11253. -/
noncomputable def v11253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 177 ⟨6, 2014, 9, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11254. -/
noncomputable def v11254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 178 ⟨6, 2014, 9, 10, #[0, 1, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11255. -/
noncomputable def v11255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2014
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid 179 ⟨6, 2014, 9, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11256. -/
noncomputable def v11256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 0 ⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11257. -/
noncomputable def v11257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 1 ⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11258. -/
noncomputable def v11258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 2 ⟨6, 2015, 0, 0, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11259. -/
noncomputable def v11259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 3 ⟨6, 2015, 0, 0, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11260. -/
noncomputable def v11260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 4 ⟨6, 2015, 0, 0, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11261. -/
noncomputable def v11261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 5 ⟨6, 2015, 0, 0, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11262. -/
noncomputable def v11262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 6 ⟨6, 2015, 0, 1, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11263. -/
noncomputable def v11263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 7 ⟨6, 2015, 0, 1, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11264. -/
noncomputable def v11264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 8 ⟨6, 2015, 0, 1, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11265. -/
noncomputable def v11265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 9 ⟨6, 2015, 0, 1, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11266. -/
noncomputable def v11266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 10 ⟨6, 2015, 0, 1, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11267. -/
noncomputable def v11267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 11 ⟨6, 2015, 0, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11268. -/
noncomputable def v11268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 12 ⟨6, 2015, 0, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11269. -/
noncomputable def v11269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 13 ⟨6, 2015, 0, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11270. -/
noncomputable def v11270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 14 ⟨6, 2015, 0, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11271. -/
noncomputable def v11271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 15 ⟨6, 2015, 0, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11272. -/
noncomputable def v11272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 16 ⟨6, 2015, 0, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11273. -/
noncomputable def v11273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 17 ⟨6, 2015, 0, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11274. -/
noncomputable def v11274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 18 ⟨6, 2015, 0, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11275. -/
noncomputable def v11275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 19 ⟨6, 2015, 0, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11276. -/
noncomputable def v11276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 20 ⟨6, 2015, 0, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11277. -/
noncomputable def v11277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 21 ⟨6, 2015, 0, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11278. -/
noncomputable def v11278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 22 ⟨6, 2015, 0, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11279. -/
noncomputable def v11279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 23 ⟨6, 2015, 0, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11280. -/
noncomputable def v11280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 24 ⟨6, 2015, 0, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11281. -/
noncomputable def v11281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 25 ⟨6, 2015, 0, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11282. -/
noncomputable def v11282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 26 ⟨6, 2015, 0, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11283. -/
noncomputable def v11283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 27 ⟨6, 2015, 0, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11284. -/
noncomputable def v11284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 28 ⟨6, 2015, 0, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11285. -/
noncomputable def v11285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 29 ⟨6, 2015, 0, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11286. -/
noncomputable def v11286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 30 ⟨6, 2015, 0, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11287. -/
noncomputable def v11287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 31 ⟨6, 2015, 0, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11288. -/
noncomputable def v11288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 32 ⟨6, 2015, 0, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11289. -/
noncomputable def v11289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 33 ⟨6, 2015, 0, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11290. -/
noncomputable def v11290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 34 ⟨6, 2015, 0, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11291. -/
noncomputable def v11291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 35 ⟨6, 2015, 0, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11292. -/
noncomputable def v11292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 36 ⟨6, 2015, 0, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11293. -/
noncomputable def v11293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 37 ⟨6, 2015, 0, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11294. -/
noncomputable def v11294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 38 ⟨6, 2015, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11295. -/
noncomputable def v11295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 39 ⟨6, 2015, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11296. -/
noncomputable def v11296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 40 ⟨6, 2015, 0, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11297. -/
noncomputable def v11297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 41 ⟨6, 2015, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11298. -/
noncomputable def v11298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 42 ⟨6, 2015, 0, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11299. -/
noncomputable def v11299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 43 ⟨6, 2015, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11300. -/
noncomputable def v11300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 44 ⟨6, 2015, 0, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11301. -/
noncomputable def v11301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 45 ⟨6, 2015, 1, 1, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11302. -/
noncomputable def v11302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 46 ⟨6, 2015, 1, 1, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11303. -/
noncomputable def v11303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 47 ⟨6, 2015, 1, 1, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11304. -/
noncomputable def v11304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 48 ⟨6, 2015, 1, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11305. -/
noncomputable def v11305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 49 ⟨6, 2015, 1, 1, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11306. -/
noncomputable def v11306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 50 ⟨6, 2015, 1, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11307. -/
noncomputable def v11307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 51 ⟨6, 2015, 1, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11308. -/
noncomputable def v11308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 52 ⟨6, 2015, 1, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11309. -/
noncomputable def v11309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 53 ⟨6, 2015, 1, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11310. -/
noncomputable def v11310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 54 ⟨6, 2015, 1, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11311. -/
noncomputable def v11311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 55 ⟨6, 2015, 1, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11312. -/
noncomputable def v11312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 56 ⟨6, 2015, 1, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11313. -/
noncomputable def v11313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 57 ⟨6, 2015, 1, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11314. -/
noncomputable def v11314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 58 ⟨6, 2015, 1, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11315. -/
noncomputable def v11315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 59 ⟨6, 2015, 1, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11316. -/
noncomputable def v11316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 60 ⟨6, 2015, 1, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11317. -/
noncomputable def v11317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 61 ⟨6, 2015, 1, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11318. -/
noncomputable def v11318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 62 ⟨6, 2015, 1, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11319. -/
noncomputable def v11319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 63 ⟨6, 2015, 1, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11320. -/
noncomputable def v11320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 64 ⟨6, 2015, 1, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11321. -/
noncomputable def v11321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 65 ⟨6, 2015, 1, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11322. -/
noncomputable def v11322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 66 ⟨6, 2015, 1, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11323. -/
noncomputable def v11323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 67 ⟨6, 2015, 1, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11324. -/
noncomputable def v11324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 68 ⟨6, 2015, 1, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11325. -/
noncomputable def v11325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 69 ⟨6, 2015, 1, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11326. -/
noncomputable def v11326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 70 ⟨6, 2015, 1, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11327. -/
noncomputable def v11327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 71 ⟨6, 2015, 1, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11328. -/
noncomputable def v11328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 72 ⟨6, 2015, 1, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11329. -/
noncomputable def v11329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 73 ⟨6, 2015, 1, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11330. -/
noncomputable def v11330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 74 ⟨6, 2015, 1, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11331. -/
noncomputable def v11331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 75 ⟨6, 2015, 1, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11332. -/
noncomputable def v11332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 76 ⟨6, 2015, 1, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11333. -/
noncomputable def v11333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 77 ⟨6, 2015, 1, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11334. -/
noncomputable def v11334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 78 ⟨6, 2015, 1, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11335. -/
noncomputable def v11335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 79 ⟨6, 2015, 1, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11336. -/
noncomputable def v11336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 80 ⟨6, 2015, 1, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11337. -/
noncomputable def v11337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 81 ⟨6, 2015, 1, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11338. -/
noncomputable def v11338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 82 ⟨6, 2015, 1, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11339. -/
noncomputable def v11339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 83 ⟨6, 2015, 1, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11340. -/
noncomputable def v11340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 84 ⟨6, 2015, 2, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11341. -/
noncomputable def v11341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 85 ⟨6, 2015, 2, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11342. -/
noncomputable def v11342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 86 ⟨6, 2015, 2, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11343. -/
noncomputable def v11343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 87 ⟨6, 2015, 2, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11344. -/
noncomputable def v11344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 88 ⟨6, 2015, 2, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11345. -/
noncomputable def v11345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 89 ⟨6, 2015, 2, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11346. -/
noncomputable def v11346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 90 ⟨6, 2015, 2, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11347. -/
noncomputable def v11347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 91 ⟨6, 2015, 2, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11348. -/
noncomputable def v11348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 92 ⟨6, 2015, 2, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11349. -/
noncomputable def v11349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 93 ⟨6, 2015, 2, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11350. -/
noncomputable def v11350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 94 ⟨6, 2015, 2, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11351. -/
noncomputable def v11351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 95 ⟨6, 2015, 2, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11352. -/
noncomputable def v11352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 96 ⟨6, 2015, 2, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11353. -/
noncomputable def v11353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 97 ⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11354. -/
noncomputable def v11354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 98 ⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11355. -/
noncomputable def v11355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 99 ⟨6, 2015, 2, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11356. -/
noncomputable def v11356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 100 ⟨6, 2015, 2, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11357. -/
noncomputable def v11357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 101 ⟨6, 2015, 2, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11358. -/
noncomputable def v11358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 102 ⟨6, 2015, 2, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11359. -/
noncomputable def v11359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 103 ⟨6, 2015, 2, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11360. -/
noncomputable def v11360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 104 ⟨6, 2015, 2, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11361. -/
noncomputable def v11361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 105 ⟨6, 2015, 2, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11362. -/
noncomputable def v11362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 106 ⟨6, 2015, 2, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11363. -/
noncomputable def v11363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 107 ⟨6, 2015, 2, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11364. -/
noncomputable def v11364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 108 ⟨6, 2015, 2, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11365. -/
noncomputable def v11365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 109 ⟨6, 2015, 2, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11366. -/
noncomputable def v11366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 110 ⟨6, 2015, 2, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11367. -/
noncomputable def v11367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 111 ⟨6, 2015, 2, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11368. -/
noncomputable def v11368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 112 ⟨6, 2015, 2, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11369. -/
noncomputable def v11369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 113 ⟨6, 2015, 2, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11370. -/
noncomputable def v11370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 114 ⟨6, 2015, 2, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11371. -/
noncomputable def v11371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 115 ⟨6, 2015, 2, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11372. -/
noncomputable def v11372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 116 ⟨6, 2015, 2, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11373. -/
noncomputable def v11373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 117 ⟨6, 2015, 2, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11374. -/
noncomputable def v11374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 118 ⟨6, 2015, 2, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11375. -/
noncomputable def v11375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 119 ⟨6, 2015, 2, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11376. -/
noncomputable def v11376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 120 ⟨6, 2015, 2, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11377. -/
noncomputable def v11377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 121 ⟨6, 2015, 2, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11378. -/
noncomputable def v11378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 122 ⟨6, 2015, 2, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11379. -/
noncomputable def v11379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 123 ⟨6, 2015, 2, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11380. -/
noncomputable def v11380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 124 ⟨6, 2015, 2, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11381. -/
noncomputable def v11381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 125 ⟨6, 2015, 2, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11382. -/
noncomputable def v11382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 126 ⟨6, 2015, 2, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11383. -/
noncomputable def v11383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 127 ⟨6, 2015, 2, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11384. -/
noncomputable def v11384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 128 ⟨6, 2015, 2, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11385. -/
noncomputable def v11385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 129 ⟨6, 2015, 2, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11386. -/
noncomputable def v11386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 130 ⟨6, 2015, 2, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11387. -/
noncomputable def v11387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 131 ⟨6, 2015, 2, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11388. -/
noncomputable def v11388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 132 ⟨6, 2015, 2, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11389. -/
noncomputable def v11389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 133 ⟨6, 2015, 2, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11390. -/
noncomputable def v11390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 134 ⟨6, 2015, 2, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11391. -/
noncomputable def v11391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 135 ⟨6, 2015, 2, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11392. -/
noncomputable def v11392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 136 ⟨6, 2015, 2, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11393. -/
noncomputable def v11393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 137 ⟨6, 2015, 2, 10, #[0, 1, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11394. -/
noncomputable def v11394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 138 ⟨6, 2015, 2, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11395. -/
noncomputable def v11395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 139 ⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11396. -/
noncomputable def v11396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 140 ⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11397. -/
noncomputable def v11397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 141 ⟨6, 2015, 4, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11398. -/
noncomputable def v11398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 142 ⟨6, 2015, 4, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11399. -/
noncomputable def v11399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 143 ⟨6, 2015, 4, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11400. -/
noncomputable def v11400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 144 ⟨6, 2015, 4, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11401. -/
noncomputable def v11401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 145 ⟨6, 2015, 4, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11402. -/
noncomputable def v11402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 146 ⟨6, 2015, 4, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11403. -/
noncomputable def v11403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 147 ⟨6, 2015, 4, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11404. -/
noncomputable def v11404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 148 ⟨6, 2015, 4, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11405. -/
noncomputable def v11405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 149 ⟨6, 2015, 4, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11406. -/
noncomputable def v11406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 150 ⟨6, 2015, 4, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11407. -/
noncomputable def v11407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 151 ⟨6, 2015, 4, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11408. -/
noncomputable def v11408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 152 ⟨6, 2015, 4, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11409. -/
noncomputable def v11409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 153 ⟨6, 2015, 4, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11410. -/
noncomputable def v11410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 154 ⟨6, 2015, 4, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11411. -/
noncomputable def v11411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 155 ⟨6, 2015, 4, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11412. -/
noncomputable def v11412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 156 ⟨6, 2015, 4, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11413. -/
noncomputable def v11413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 157 ⟨6, 2015, 4, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11414. -/
noncomputable def v11414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 158 ⟨6, 2015, 4, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11415. -/
noncomputable def v11415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 159 ⟨6, 2015, 4, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11416. -/
noncomputable def v11416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 160 ⟨6, 2015, 4, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11417. -/
noncomputable def v11417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 161 ⟨6, 2015, 4, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11418. -/
noncomputable def v11418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 162 ⟨6, 2015, 4, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11419. -/
noncomputable def v11419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 163 ⟨6, 2015, 4, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11420. -/
noncomputable def v11420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 164 ⟨6, 2015, 4, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11421. -/
noncomputable def v11421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 165 ⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11422. -/
noncomputable def v11422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 166 ⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11423. -/
noncomputable def v11423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 167 ⟨6, 2015, 6, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11424. -/
noncomputable def v11424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 168 ⟨6, 2015, 6, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11425. -/
noncomputable def v11425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 169 ⟨6, 2015, 6, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11426. -/
noncomputable def v11426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 170 ⟨6, 2015, 6, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11427. -/
noncomputable def v11427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 171 ⟨6, 2015, 6, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11428. -/
noncomputable def v11428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 172 ⟨6, 2015, 6, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11429. -/
noncomputable def v11429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 173 ⟨6, 2015, 6, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11430. -/
noncomputable def v11430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 174 ⟨6, 2015, 6, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11431. -/
noncomputable def v11431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 175 ⟨6, 2015, 6, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11432. -/
noncomputable def v11432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 176 ⟨6, 2015, 6, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11433. -/
noncomputable def v11433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 177 ⟨6, 2015, 6, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11434. -/
noncomputable def v11434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 178 ⟨6, 2015, 6, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11435. -/
noncomputable def v11435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 179 ⟨6, 2015, 6, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11436. -/
noncomputable def v11436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 180 ⟨6, 2015, 6, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11437. -/
noncomputable def v11437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 181 ⟨6, 2015, 6, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11438. -/
noncomputable def v11438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 182 ⟨6, 2015, 6, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11439. -/
noncomputable def v11439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 183 ⟨6, 2015, 6, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11440. -/
noncomputable def v11440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 184 ⟨6, 2015, 6, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11441. -/
noncomputable def v11441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 185 ⟨6, 2015, 6, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11442. -/
noncomputable def v11442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 186 ⟨6, 2015, 6, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11443. -/
noncomputable def v11443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 187 ⟨6, 2015, 6, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11444. -/
noncomputable def v11444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 188 ⟨6, 2015, 6, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11445. -/
noncomputable def v11445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 189 ⟨6, 2015, 6, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11446. -/
noncomputable def v11446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 190 ⟨6, 2015, 6, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11447. -/
noncomputable def v11447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 191 ⟨6, 2015, 6, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11448. -/
noncomputable def v11448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 192 ⟨6, 2015, 6, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11449. -/
noncomputable def v11449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 193 ⟨6, 2015, 6, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11450. -/
noncomputable def v11450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 194 ⟨6, 2015, 6, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11451. -/
noncomputable def v11451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 195 ⟨6, 2015, 6, 10, #[0, 0, 0, 1,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11452. -/
noncomputable def v11452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 196 ⟨6, 2015, 6, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11453. -/
noncomputable def v11453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 197 ⟨6, 2015, 6, 10, #[0, 1, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11454. -/
noncomputable def v11454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 198 ⟨6, 2015, 6, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11455. -/
noncomputable def v11455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 199 ⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11456. -/
noncomputable def v11456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 200 ⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11457. -/
noncomputable def v11457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 201 ⟨6, 2015, 8, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11458. -/
noncomputable def v11458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 202 ⟨6, 2015, 8, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11459. -/
noncomputable def v11459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 203 ⟨6, 2015, 8, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11460. -/
noncomputable def v11460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 204 ⟨6, 2015, 8, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11461. -/
noncomputable def v11461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 205 ⟨6, 2015, 8, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11462. -/
noncomputable def v11462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 206 ⟨6, 2015, 8, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11463. -/
noncomputable def v11463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 207 ⟨6, 2015, 8, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11464. -/
noncomputable def v11464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 208 ⟨6, 2015, 8, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11465. -/
noncomputable def v11465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 209 ⟨6, 2015, 8, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11466. -/
noncomputable def v11466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 210 ⟨6, 2015, 8, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11467. -/
noncomputable def v11467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 211 ⟨6, 2015, 8, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11468. -/
noncomputable def v11468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 212 ⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11469. -/
noncomputable def v11469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 213 ⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11470. -/
noncomputable def v11470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 214 ⟨6, 2015, 9, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11471. -/
noncomputable def v11471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 215 ⟨6, 2015, 9, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11472. -/
noncomputable def v11472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 216 ⟨6, 2015, 9, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11473. -/
noncomputable def v11473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 217 ⟨6, 2015, 9, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11474. -/
noncomputable def v11474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 218 ⟨6, 2015, 9, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11475. -/
noncomputable def v11475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 219 ⟨6, 2015, 9, 10, #[0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11476. -/
noncomputable def v11476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 220 ⟨6, 2015, 9, 10, #[0, 0, 0, 0,
    0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11477. -/
noncomputable def v11477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 221 ⟨6, 2015, 9, 10, #[0, 0, 0, 0,
    1, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11478. -/
noncomputable def v11478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 222 ⟨6, 2015, 9, 10, #[0, 0, 1, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11479. -/
noncomputable def v11479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 223 ⟨6, 2015, 9, 10, #[0, 1, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11480. -/
noncomputable def v11480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayCatalogueKeys.Size6.keys2015
    EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid 224 ⟨6, 2015, 9, 10, #[1, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 6 active vertices and adjacency mask 2046. -/
noncomputable def group6Mask2046 : List PatternKey := [⟨6, 2046, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    2046, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2046, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2046, 1, 1, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 2046, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2046, 1, 1, #[1, 0, 0, 0, 0, 0]⟩,
    ⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2046, 1, 2,
    #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2046, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 2046, 1, 2, #[0, 0, 1, 0, 0,
    0]⟩, ⟨6, 2046, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2046, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2046,
    1, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2046, 1, 4, #[0, 0, 0,
    0, 1, 0]⟩, ⟨6, 2046, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2046, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6,
    2046, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 1, 5, #[0,
    0, 0, 0, 0, 1]⟩, ⟨6, 2046, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2046, 1, 5, #[0, 0, 1, 0, 0, 0]⟩,
    ⟨6, 2046, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2046, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 1, 6,
    #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2046, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2046, 1, 6, #[0, 0, 0, 1, 0,
    0]⟩, ⟨6, 2046, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2046, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2046,
    1, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 1, 8, #[0, 0, 0,
    0, 0, 1]⟩, ⟨6, 2046, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2046, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6,
    2046, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2046, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 1, 9, #[0,
    0, 0, 0, 0, 0]⟩, ⟨6, 2046, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2046, 1, 9, #[0, 0, 0, 0, 1, 0]⟩,
    ⟨6, 2046, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 2046, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2046, 1, 9,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2046, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0,
    0]⟩, ⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2046, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2046,
    2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 2046, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2046, 2, 2, #[0, 1, 0,
    0, 0, 0]⟩, ⟨6, 2046, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    2046, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2046, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2046, 2, 3, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 2046, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2046, 2, 3, #[1, 0, 0, 0, 0, 0]⟩,
    ⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2046, 2, 4,
    #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2046, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 2046, 2, 4, #[0, 0, 1, 0, 0,
    0]⟩, ⟨6, 2046, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2046, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2046,
    2, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2046, 2, 6, #[0, 0, 0,
    0, 1, 0]⟩, ⟨6, 2046, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 2046, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6,
    2046, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2046, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 2, 7, #[0,
    0, 0, 0, 0, 1]⟩, ⟨6, 2046, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2046, 2, 7, #[0, 0, 1, 0, 0, 0]⟩,
    ⟨6, 2046, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 2, 8,
    #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2046, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2046, 2, 8, #[0, 0, 0, 1, 0,
    0]⟩, ⟨6, 2046, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2046, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2046,
    2, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 2, 9, #[0, 0, 0,
    0, 0, 1]⟩, ⟨6, 2046, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2046, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6,
    2046, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2046, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2046, 2, 9, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 2046, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 2, 10, #[0, 0, 0, 0, 0, 1]
    ⟩, ⟨6, 2046, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2046, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 2046,
    2, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2046, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2046, 2, 10, #[1, 0,
    0, 0, 0, 0]⟩, ⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨
    6, 2046, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2046, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2046, 4, 4,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2046, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 4, 8, #[0, 0, 0, 0, 0,
    0]⟩, ⟨6, 2046, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2046, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2046,
    4, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2046, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2046, 4, 9, #[0, 0, 0,
    0, 0, 0]⟩, ⟨6, 2046, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2046, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    2046, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 2046, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2046, 4, 9, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 2046, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0, 0]⟩,
    ⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2046, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2046, 9, 9,
    #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 2046, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2046, 9, 9, #[0, 1, 0, 0, 0,
    0]⟩, ⟨6, 2046, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2046,
    9, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2046, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2046, 9, 10, #[0, 1,
    0, 0, 0, 0]⟩]
theorem group6_2046_valid : ∀ k ∈ group6Mask2046, ∃ K, serialize K = k :=
  sharedTargetsWithActionsOK_sound (2046 : ActiveMask 4) (ReplayMin.Minimum6.minimum _ (by
    decide +kernel)) ReplayCompact.Counts6.actions112 ReplayCompact.Counts6.actionsOK112 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 11481. -/
noncomputable def v11481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 0 ⟨6, 2046, 1, 1, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11482. -/
noncomputable def v11482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 1 ⟨6, 2046, 1, 1, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11483. -/
noncomputable def v11483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 2 ⟨6, 2046, 1, 1, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11484. -/
noncomputable def v11484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 3 ⟨6, 2046, 1, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11485. -/
noncomputable def v11485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 4 ⟨6, 2046, 1, 1, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11486. -/
noncomputable def v11486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 5 ⟨6, 2046, 1, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11487. -/
noncomputable def v11487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 6 ⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11488. -/
noncomputable def v11488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 7 ⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11489. -/
noncomputable def v11489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 8 ⟨6, 2046, 1, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11490. -/
noncomputable def v11490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 9 ⟨6, 2046, 1, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11491. -/
noncomputable def v11491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 10 ⟨6, 2046, 1, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11492. -/
noncomputable def v11492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 11 ⟨6, 2046, 1, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11493. -/
noncomputable def v11493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 12 ⟨6, 2046, 1, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11494. -/
noncomputable def v11494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 13 ⟨6, 2046, 1, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11495. -/
noncomputable def v11495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 14 ⟨6, 2046, 1, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11496. -/
noncomputable def v11496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 15 ⟨6, 2046, 1, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11497. -/
noncomputable def v11497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 16 ⟨6, 2046, 1, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11498. -/
noncomputable def v11498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 17 ⟨6, 2046, 1, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11499. -/
noncomputable def v11499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 18 ⟨6, 2046, 1, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11500. -/
noncomputable def v11500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 19 ⟨6, 2046, 1, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11501. -/
noncomputable def v11501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 20 ⟨6, 2046, 1, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11502. -/
noncomputable def v11502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 21 ⟨6, 2046, 1, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11503. -/
noncomputable def v11503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 22 ⟨6, 2046, 1, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11504. -/
noncomputable def v11504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 23 ⟨6, 2046, 1, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11505. -/
noncomputable def v11505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 24 ⟨6, 2046, 1, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11506. -/
noncomputable def v11506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 25 ⟨6, 2046, 1, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11507. -/
noncomputable def v11507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 26 ⟨6, 2046, 1, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11508. -/
noncomputable def v11508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 27 ⟨6, 2046, 1, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11509. -/
noncomputable def v11509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 28 ⟨6, 2046, 1, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11510. -/
noncomputable def v11510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 29 ⟨6, 2046, 1, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11511. -/
noncomputable def v11511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 30 ⟨6, 2046, 1, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11512. -/
noncomputable def v11512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 31 ⟨6, 2046, 1, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11513. -/
noncomputable def v11513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 32 ⟨6, 2046, 1, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11514. -/
noncomputable def v11514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 33 ⟨6, 2046, 1, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11515. -/
noncomputable def v11515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 34 ⟨6, 2046, 1, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11516. -/
noncomputable def v11516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 35 ⟨6, 2046, 1, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11517. -/
noncomputable def v11517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 36 ⟨6, 2046, 1, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11518. -/
noncomputable def v11518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 37 ⟨6, 2046, 1, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11519. -/
noncomputable def v11519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 38 ⟨6, 2046, 1, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11520. -/
noncomputable def v11520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 39 ⟨6, 2046, 1, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11521. -/
noncomputable def v11521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 40 ⟨6, 2046, 1, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11522. -/
noncomputable def v11522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 41 ⟨6, 2046, 1, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11523. -/
noncomputable def v11523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 42 ⟨6, 2046, 1, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11524. -/
noncomputable def v11524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 43 ⟨6, 2046, 1, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11525. -/
noncomputable def v11525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 44 ⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11526. -/
noncomputable def v11526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 45 ⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11527. -/
noncomputable def v11527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 46 ⟨6, 2046, 2, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11528. -/
noncomputable def v11528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 47 ⟨6, 2046, 2, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11529. -/
noncomputable def v11529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 48 ⟨6, 2046, 2, 2, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11530. -/
noncomputable def v11530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 49 ⟨6, 2046, 2, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11531. -/
noncomputable def v11531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 50 ⟨6, 2046, 2, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11532. -/
noncomputable def v11532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 51 ⟨6, 2046, 2, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11533. -/
noncomputable def v11533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 52 ⟨6, 2046, 2, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11534. -/
noncomputable def v11534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 53 ⟨6, 2046, 2, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11535. -/
noncomputable def v11535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 54 ⟨6, 2046, 2, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11536. -/
noncomputable def v11536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 55 ⟨6, 2046, 2, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11537. -/
noncomputable def v11537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 56 ⟨6, 2046, 2, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11538. -/
noncomputable def v11538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 57 ⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11539. -/
noncomputable def v11539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 58 ⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11540. -/
noncomputable def v11540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 59 ⟨6, 2046, 2, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11541. -/
noncomputable def v11541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 60 ⟨6, 2046, 2, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11542. -/
noncomputable def v11542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 61 ⟨6, 2046, 2, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11543. -/
noncomputable def v11543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 62 ⟨6, 2046, 2, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11544. -/
noncomputable def v11544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 63 ⟨6, 2046, 2, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11545. -/
noncomputable def v11545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 64 ⟨6, 2046, 2, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11546. -/
noncomputable def v11546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 65 ⟨6, 2046, 2, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11547. -/
noncomputable def v11547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 66 ⟨6, 2046, 2, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11548. -/
noncomputable def v11548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 67 ⟨6, 2046, 2, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11549. -/
noncomputable def v11549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 68 ⟨6, 2046, 2, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11550. -/
noncomputable def v11550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 69 ⟨6, 2046, 2, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11551. -/
noncomputable def v11551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 70 ⟨6, 2046, 2, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11552. -/
noncomputable def v11552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 71 ⟨6, 2046, 2, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11553. -/
noncomputable def v11553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 72 ⟨6, 2046, 2, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11554. -/
noncomputable def v11554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 73 ⟨6, 2046, 2, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11555. -/
noncomputable def v11555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 74 ⟨6, 2046, 2, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11556. -/
noncomputable def v11556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 75 ⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11557. -/
noncomputable def v11557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 76 ⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11558. -/
noncomputable def v11558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 77 ⟨6, 2046, 2, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11559. -/
noncomputable def v11559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 78 ⟨6, 2046, 2, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11560. -/
noncomputable def v11560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 79 ⟨6, 2046, 2, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11561. -/
noncomputable def v11561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 80 ⟨6, 2046, 2, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11562. -/
noncomputable def v11562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 81 ⟨6, 2046, 2, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11563. -/
noncomputable def v11563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 82 ⟨6, 2046, 2, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11564. -/
noncomputable def v11564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 83 ⟨6, 2046, 2, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11565. -/
noncomputable def v11565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 84 ⟨6, 2046, 2, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11566. -/
noncomputable def v11566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 85 ⟨6, 2046, 2, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11567. -/
noncomputable def v11567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 86 ⟨6, 2046, 2, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11568. -/
noncomputable def v11568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 87 ⟨6, 2046, 2, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11569. -/
noncomputable def v11569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 88 ⟨6, 2046, 2, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11570. -/
noncomputable def v11570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 89 ⟨6, 2046, 2, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11571. -/
noncomputable def v11571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 90 ⟨6, 2046, 2, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11572. -/
noncomputable def v11572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 91 ⟨6, 2046, 2, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11573. -/
noncomputable def v11573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 92 ⟨6, 2046, 2, 10, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11574. -/
noncomputable def v11574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 93 ⟨6, 2046, 2, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11575. -/
noncomputable def v11575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 94 ⟨6, 2046, 2, 10, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11576. -/
noncomputable def v11576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 95 ⟨6, 2046, 2, 10, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11577. -/
noncomputable def v11577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 96 ⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11578. -/
noncomputable def v11578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 97 ⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11579. -/
noncomputable def v11579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 98 ⟨6, 2046, 4, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11580. -/
noncomputable def v11580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 99 ⟨6, 2046, 4, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11581. -/
noncomputable def v11581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 100 ⟨6, 2046, 4, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11582. -/
noncomputable def v11582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 101 ⟨6, 2046, 4, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11583. -/
noncomputable def v11583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 102 ⟨6, 2046, 4, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11584. -/
noncomputable def v11584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 103 ⟨6, 2046, 4, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11585. -/
noncomputable def v11585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 104 ⟨6, 2046, 4, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11586. -/
noncomputable def v11586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 105 ⟨6, 2046, 4, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11587. -/
noncomputable def v11587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 106 ⟨6, 2046, 4, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11588. -/
noncomputable def v11588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 107 ⟨6, 2046, 4, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11589. -/
noncomputable def v11589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 108 ⟨6, 2046, 4, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11590. -/
noncomputable def v11590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 109 ⟨6, 2046, 4, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11591. -/
noncomputable def v11591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 110 ⟨6, 2046, 4, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11592. -/
noncomputable def v11592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 111 ⟨6, 2046, 4, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11593. -/
noncomputable def v11593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 112 ⟨6, 2046, 4, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11594. -/
noncomputable def v11594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 113 ⟨6, 2046, 4, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11595. -/
noncomputable def v11595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 114 ⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11596. -/
noncomputable def v11596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 115 ⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11597. -/
noncomputable def v11597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 116 ⟨6, 2046, 9, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11598. -/
noncomputable def v11598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 117 ⟨6, 2046, 9, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11599. -/
noncomputable def v11599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 118 ⟨6, 2046, 9, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11600. -/
noncomputable def v11600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 119 ⟨6, 2046, 9, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11601. -/
noncomputable def v11601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 120 ⟨6, 2046, 9, 10, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11602. -/
noncomputable def v11602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 121 ⟨6, 2046, 9, 10, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11603. -/
noncomputable def v11603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 122 ⟨6, 2046, 9, 10, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11604. -/
noncomputable def v11604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 123 ⟨6, 2046, 9, 10, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 11605. -/
noncomputable def v11605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask2046 group6_2046_valid 124 ⟨6, 2046, 9, 10, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
end EN.Certificate.SharedKeys
