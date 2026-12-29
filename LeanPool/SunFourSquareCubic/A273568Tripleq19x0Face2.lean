/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x0 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x0f2` for the tripleq19x0face2 case. -/
noncomputable def q19x0f2 : Tree := (.split [] (.leaf [o19x25])
 (.split [o19x156, o19x381, o19x215, o19x107, o19x416, o19x449, o19x207, o19x218, o19x450,
   o19x451, o19x452, o19x453, o19x454, o19x455, o19x222, o19x456, o19x123, o19x457, o19x422,
   o19x213, o19x120] (.leaf [o19x25])
 (.leaf [o19x25])
 (.split [o19x432, o19x128, o19x93, o19x216, o19x31, o19x434, o19x458, o19x459, o19x460, o19x161,
   o19x430, o19x352, o19x461, o19x462, o19x463] (.leaf [o19x25])
 (.split [o19x359,o19x423,o19x73,o19x219,o19x117,o19x464] (.leaf [o19x25])
 (.leaf [o19x25])
 (.leaf [o19x230,o19x465])
 (.leaf [o19x465,o19x466]))
 (.split [o19x359,o19x219] (.leaf [o19x423,o19x117,o19x467,o19x464,o19x468,o19x465,o19x466])
 (.leaf [o19x127,o19x230,o19x73])
 (.leaf [o19x127,o19x442,o19x230,o19x467,o19x468])
 (.leaf [o19x127,o19x230,o19x467,o19x466]))
 (.split [o19x423,o19x117,o19x469,o19x467,o19x464,o19x466] (.leaf [o19x25])
 (.leaf [o19x359,o19x219,o19x431])
 (.leaf [o19x359,o19x219])
 (.leaf [o19x204,o19x470,o19x350])))
 (.split [o19x432, o19x423, o19x216, o19x31, o19x471, o19x459, o19x117, o19x431, o19x469,
   o19x467, o19x161, o19x472, o19x473, o19x474, o19x466, o19x475, o19x476, o19x477] (.leaf
   [o19x25])
 (.leaf [o19x25])
 (.split [o19x204,o19x93,o19x434,o19x470,o19x350,o19x478,o19x460,o19x462] (.leaf [o19x25])
 (.leaf [o19x25])
 (.leaf [])
 (.leaf [o19x25]))
 (.leaf [o19x25])))
 (.split [o19x156, o19x381, o19x432, o19x340, o19x212, o19x471, o19x199, o19x425, o19x458,
   o19x479, o19x459, o19x480, o19x460, o19x481, o19x161, o19x430, o19x352, o19x438, o19x462,
   o19x463, o19x356] (.split [o19x204, o19x215, o19x449, o19x434, o19x267, o19x350, o19x452,
   o19x214, o19x482, o19x469, o19x483, o19x472, o19x473, o19x461, o19x466, o19x422, o19x476,
   o19x477] (.leaf [o19x262])
 (.split [o19x423,o19x327,o19x216,o19x470,o19x117,o19x478,o19x454,o19x456] (.leaf [o19x262])
 (.leaf [])
 (.leaf [o19x262])
 (.leaf [o19x262]))
 (.leaf [o19x262])
 (.leaf [o19x262]))
 (.split [o19x360, o19x215, o19x327, o19x216, o19x198, o19x434, o19x451, o19x452, o19x454,
   o19x455, o19x467, o19x456, o19x422, o19x213, o19x120] (.split [o19x204, o19x350, o19x469,
   o19x461, o19x466, o19x484] (.leaf [o19x423, o19x117, o19x478])
 (.leaf [o19x127,o19x435])
 (.leaf [o19x127,o19x435,o19x214])
 (.leaf [o19x262]))
 (.split [o19x127,o19x435] (.leaf [o19x359,o19x442,o19x469,o19x461])
 (.leaf [o19x359,o19x442,o19x230,o19x485,o19x461])
 (.leaf [o19x359,o19x442,o19x312])
 (.leaf [o19x204,o19x350,o19x469,o19x486,o19x485,o19x461,o19x484]))
 (.split [o19x127,o19x204,o19x312,o19x435,o19x350,o19x484] (.leaf [o19x469,o19x486])
 (.leaf [o19x442,o19x486])
 (.leaf [o19x262])
 (.leaf [o19x262]))
 (.leaf [o19x262]))
 (.leaf [o19x262])
 (.leaf [o19x262]))
 (.leaf [o19x262]))
theorem okq19x0f2 : (covered 19 dirs19 (0, 1, 3) (0, 1, 0) (1, 0, 1) q19x0f2 |||
  (sunMask% [
      "1402z44/4z46/1z142/40c06000000004z33/1z39/2z102/4201z18/8z2366/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
