/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves23
public import LeanPool.SunFourSquareCubic.A273568TripleMasks23
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq23x0 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q23x0f2` for the tripleq23x0face2 case. -/
noncomputable def q23x0f2Part0000 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0001 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0002 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0003 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0004 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0005 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0006 : Tree := (.leaf [o23x556,o23x510])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0007 : Tree := (.leaf [o23x331])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0008 : Tree := (.split [o23x467, o23x427, o23x127, o23x170,
    o23x86, o23x135, o23x592, o23x95, o23x266, o23x107] q23x0f2Part0004 q23x0f2Part0005
    q23x0f2Part0006 q23x0f2Part0007)
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0009 : Tree := (.leaf [o23x86, o23x266])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0010 : Tree := (.leaf [o23x172,o23x86,o23x266,o23x510])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0011 : Tree := (.leaf [o23x172,o23x170,o23x223,o23x510])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0012 : Tree := (.leaf [o23x172,o23x223])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0013 : Tree := (.split [o23x467, o23x307, o23x427, o23x127,
    o23x593, o23x592, o23x558, o23x331, o23x506] q23x0f2Part0009 q23x0f2Part0010
    q23x0f2Part0011 q23x0f2Part0012)
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0014 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0015 : Tree := (.leaf
    [o23x467,o23x307,o23x427,o23x127,o23x86,o23x593])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0016 : Tree := (.leaf
    [o23x467,o23x307,o23x427,o23x127,o23x593,o23x594])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0017 : Tree := (.leaf [o23x307,o23x170,o23x593,o23x595])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0018 : Tree := (.split
    [o23x546,o23x553,o23x592,o23x95,o23x401,o23x547,o23x331,o23x506] q23x0f2Part0014
    q23x0f2Part0015 q23x0f2Part0016 q23x0f2Part0017)
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0019 : Tree := (.split [o23x4, o23x581, o23x279, o23x582,
    o23x583, o23x584, o23x585, o23x277, o23x550, o23x159,
   o23x101, o23x290, o23x178, o23x500, o23x586, o23x206, o23x587, o23x588, o23x589, o23x590,
   o23x491, o23x189, o23x545, o23x540, o23x228, o23x288, o23x289, o23x272, o23x591]
    q23x0f2Part0003 q23x0f2Part0008 q23x0f2Part0013 q23x0f2Part0018)
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0020 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0021 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0022 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0023 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0024 : Tree := (.leaf
    [o23x292,o23x583,o23x593,o23x401,o23x500,o23x604])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0025 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0026 : Tree := (.split [o23x546, o23x465, o23x158, o23x602,
    o23x550, o23x101, o23x290, o23x178, o23x603,
   o23x527, o23x470, o23x206, o23x228, o23x506, o23x289, o23x591] q23x0f2Part0022
    q23x0f2Part0023 q23x0f2Part0024 q23x0f2Part0025)
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0027 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0028 : Tree := (.split [o23x564, o23x581, o23x170, o23x582,
    o23x247, o23x281, o23x282, o23x95, o23x596,
   o23x595, o23x159, o23x597, o23x598, o23x587, o23x590, o23x599, o23x189, o23x600, o23x331,
   o23x601] q23x0f2Part0020 q23x0f2Part0021 q23x0f2Part0026 q23x0f2Part0027)
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0029 : Tree := (.split [o23x211, o23x495, o23x269, o23x169,
    o23x130, o23x270, o23x39, o23x574, o23x565,
   o23x555, o23x575, o23x293, o23x138, o23x44, o23x283, o23x576, o23x104, o23x557, o23x218,
   o23x577, o23x18, o23x19, o23x267, o23x298, o23x274, o23x578, o23x222, o23x579, o23x580]
    q23x0f2Part0001 q23x0f2Part0002 q23x0f2Part0019 q23x0f2Part0028)
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0030 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0031 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0032 : Tree := (.leaf
    [o23x564,o23x584,o23x592,o23x101,o23x228,o23x591])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0033 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0034 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0035 : Tree := (.split [o23x270, o23x170, o23x454, o23x595,
    o23x277, o23x401, o23x290, o23x178, o23x218,
   o23x500, o23x558, o23x604, o23x491, o23x189, o23x617, o23x259] q23x0f2Part0031
    q23x0f2Part0032 q23x0f2Part0033 q23x0f2Part0034)
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0036 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0037 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0038 : Tree := (.split [o23x292, o23x581, o23x582, o23x465,
    o23x611, o23x391, o23x555, o23x525, o23x556,
   o23x602, o23x455, o23x19, o23x470, o23x612, o23x613, o23x549, o23x580, o23x614, o23x615,
   o23x616] q23x0f2Part0030 q23x0f2Part0035 q23x0f2Part0036 q23x0f2Part0037)
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0039 : Tree := (.leaf [o23x4,
   o23x465, o23x584, o23x602])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0040 : Tree := (.leaf
    [o23x172,o23x427,o23x127,o23x4,o23x584,o23x589])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0041 : Tree := (.leaf
    [o23x172,o23x427,o23x127,o23x4,o23x383,o23x465,o23x584])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0042 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0043 : Tree := (.split [o23x270, o23x279, o23x391, o23x583,
    o23x101, o23x218, o23x19, o23x274] q23x0f2Part0039 q23x0f2Part0040 q23x0f2Part0041
    q23x0f2Part0042)
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0044 : Tree := (.leaf [o23x467, o23x510])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0045 : Tree := (.leaf [o23x467,o23x465,o23x223,o23x510])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0046 : Tree := (.leaf [o23x467,o23x383,o23x544,o23x223])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0047 : Tree := (.leaf [o23x383,o23x544])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0048 : Tree := (.split [o23x172, o23x427, o23x127, o23x4,
    o23x583, o23x584, o23x218, o23x19, o23x289] q23x0f2Part0044 q23x0f2Part0045
    q23x0f2Part0046 q23x0f2Part0047)
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0049 : Tree := (.leaf [o23x19])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0050 : Tree := (.leaf [o23x281,o23x223])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0051 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0052 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0053 : Tree := (.split [o23x172, o23x427, o23x127, o23x383,
    o23x429, o23x465, o23x391, o23x454, o23x544,
   o23x420] q23x0f2Part0049 q23x0f2Part0050 q23x0f2Part0051 q23x0f2Part0052)
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0054 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0055 : Tree := (.split [o23x307, o23x581, o23x582, o23x553,
    o23x618, o23x593, o23x592, o23x277, o23x550,
   o23x455, o23x401, o23x290, o23x178, o23x557, o23x249, o23x500, o23x470, o23x267, o23x206,
   o23x578, o23x558, o23x276, o23x604, o23x491, o23x619, o23x580, o23x228, o23x594, o23x616]
    q23x0f2Part0043 q23x0f2Part0048 q23x0f2Part0053 q23x0f2Part0054)
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0056 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0057 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0058 : Tree := (.split [o23x211, o23x495, o23x269, o23x169,
    o23x428, o23x336, o23x546, o23x343, o23x434,
   o23x554, o23x605, o23x565, o23x606, o23x282, o23x293, o23x607, o23x608, o23x587, o23x547,
   o23x570, o23x545, o23x331, o23x332, o23x609, o23x422, o23x506, o23x288, o23x509, o23x610]
    q23x0f2Part0038 q23x0f2Part0055 q23x0f2Part0056 q23x0f2Part0057)
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0059 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f2Part0060 : Tree := (.split [] q23x0f2Part0000 q23x0f2Part0029
    q23x0f2Part0058 q23x0f2Part0059)

/-- Generated certificate tree. -/
noncomputable def q23x0f2 : Tree := q23x0f2Part0060
theorem okq23x0f2 : (covered 23 dirs23 (0, 1, 3) (0, 1, 0) (1, 0, 1) q23x0f2 |||
  (sunMask% [
      "1002001z55/60200001010008z62/1012009z16/1z40/24z26/1z40/41z72/1z28/c008z36/100",
      "2001z25/8z32/4z12/1z20/2z107/1010008z24/4z32/20004z63/8z36/48z59/1000000104z64",
      "/20084z31/42z25/1z3109/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
