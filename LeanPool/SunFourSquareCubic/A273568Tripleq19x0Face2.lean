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
noncomputable def q19x0f2_part_0000 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0001 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0002 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0003 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0004 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0005 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0006 : Tree := (.leaf [o19x230,o19x465])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0007 : Tree := (.leaf [o19x465,o19x466])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0008 : Tree := (.split
    [o19x359,o19x423,o19x73,o19x219,o19x117,o19x464] q19x0f2_part_0004 q19x0f2_part_0005
    q19x0f2_part_0006 q19x0f2_part_0007)
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0009 : Tree := (.leaf
    [o19x423,o19x117,o19x467,o19x464,o19x468,o19x465,o19x466])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0010 : Tree := (.leaf [o19x127,o19x230,o19x73])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0011 : Tree := (.leaf
    [o19x127,o19x442,o19x230,o19x467,o19x468])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0012 : Tree := (.leaf [o19x127,o19x230,o19x467,o19x466])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0013 : Tree := (.split [o19x359,o19x219] q19x0f2_part_0009
    q19x0f2_part_0010 q19x0f2_part_0011 q19x0f2_part_0012)
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0014 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0015 : Tree := (.leaf [o19x359,o19x219,o19x431])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0016 : Tree := (.leaf [o19x359,o19x219])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0017 : Tree := (.leaf [o19x204,o19x470,o19x350])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0018 : Tree := (.split
    [o19x423,o19x117,o19x469,o19x467,o19x464,o19x466] q19x0f2_part_0014 q19x0f2_part_0015
    q19x0f2_part_0016 q19x0f2_part_0017)
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0019 : Tree := (.split [o19x432, o19x128, o19x93, o19x216,
    o19x31, o19x434, o19x458, o19x459, o19x460, o19x161,
   o19x430, o19x352, o19x461, o19x462, o19x463] q19x0f2_part_0003 q19x0f2_part_0008
    q19x0f2_part_0013 q19x0f2_part_0018)
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0020 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0021 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0022 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0023 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0024 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0025 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0026 : Tree := (.split
    [o19x204,o19x93,o19x434,o19x470,o19x350,o19x478,o19x460,o19x462] q19x0f2_part_0022
    q19x0f2_part_0023 q19x0f2_part_0024 q19x0f2_part_0025)
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0027 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0028 : Tree := (.split [o19x432, o19x423, o19x216, o19x31,
    o19x471, o19x459, o19x117, o19x431, o19x469,
   o19x467, o19x161, o19x472, o19x473, o19x474, o19x466, o19x475, o19x476, o19x477]
    q19x0f2_part_0020 q19x0f2_part_0021 q19x0f2_part_0026 q19x0f2_part_0027)
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0029 : Tree := (.split [o19x156, o19x381, o19x215, o19x107,
    o19x416, o19x449, o19x207, o19x218, o19x450,
   o19x451, o19x452, o19x453, o19x454, o19x455, o19x222, o19x456, o19x123, o19x457, o19x422,
   o19x213, o19x120] q19x0f2_part_0001 q19x0f2_part_0002 q19x0f2_part_0019 q19x0f2_part_0028)
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0030 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0031 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0032 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0033 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0034 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0035 : Tree := (.split
    [o19x423,o19x327,o19x216,o19x470,o19x117,o19x478,o19x454,o19x456] q19x0f2_part_0031
    q19x0f2_part_0032 q19x0f2_part_0033 q19x0f2_part_0034)
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0036 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0037 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0038 : Tree := (.split [o19x204, o19x215, o19x449, o19x434,
    o19x267, o19x350, o19x452,
   o19x214, o19x482, o19x469, o19x483, o19x472, o19x473, o19x461, o19x466, o19x422, o19x476,
   o19x477] q19x0f2_part_0030 q19x0f2_part_0035 q19x0f2_part_0036 q19x0f2_part_0037)
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0039 : Tree := (.leaf [o19x423, o19x117, o19x478])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0040 : Tree := (.leaf [o19x127,o19x435])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0041 : Tree := (.leaf [o19x127,o19x435,o19x214])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0042 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0043 : Tree := (.split [o19x204, o19x350, o19x469,
   o19x461, o19x466, o19x484] q19x0f2_part_0039 q19x0f2_part_0040 q19x0f2_part_0041
    q19x0f2_part_0042)
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0044 : Tree := (.leaf [o19x359,o19x442,o19x469,o19x461])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0045 : Tree := (.leaf
    [o19x359,o19x442,o19x230,o19x485,o19x461])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0046 : Tree := (.leaf [o19x359,o19x442,o19x312])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0047 : Tree := (.leaf
    [o19x204,o19x350,o19x469,o19x486,o19x485,o19x461,o19x484])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0048 : Tree := (.split [o19x127,o19x435] q19x0f2_part_0044
    q19x0f2_part_0045 q19x0f2_part_0046 q19x0f2_part_0047)
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0049 : Tree := (.leaf [o19x469,o19x486])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0050 : Tree := (.leaf [o19x442,o19x486])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0051 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0052 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0053 : Tree := (.split
    [o19x127,o19x204,o19x312,o19x435,o19x350,o19x484] q19x0f2_part_0049 q19x0f2_part_0050
    q19x0f2_part_0051 q19x0f2_part_0052)
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0054 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0055 : Tree := (.split [o19x360, o19x215, o19x327, o19x216,
    o19x198, o19x434, o19x451, o19x452, o19x454,
   o19x455, o19x467, o19x456, o19x422, o19x213, o19x120] q19x0f2_part_0043 q19x0f2_part_0048
    q19x0f2_part_0053 q19x0f2_part_0054)
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0056 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0057 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0058 : Tree := (.split [o19x156, o19x381, o19x432, o19x340,
    o19x212, o19x471, o19x199, o19x425, o19x458,
   o19x479, o19x459, o19x480, o19x460, o19x481, o19x161, o19x430, o19x352, o19x438, o19x462,
   o19x463, o19x356] q19x0f2_part_0038 q19x0f2_part_0055 q19x0f2_part_0056 q19x0f2_part_0057)
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0059 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f2_part_0060 : Tree := (.split [] q19x0f2_part_0000 q19x0f2_part_0029
    q19x0f2_part_0058 q19x0f2_part_0059)

/-- Generated certificate tree. -/
noncomputable def q19x0f2 : Tree := q19x0f2_part_0060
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
