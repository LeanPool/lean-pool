/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMasks29
public import LeanPool.SunFourSquareCubic.A273568TripleMoves29
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq29x0 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q29x0f2` for the tripleq29x0face2 case. -/
noncomputable def q29x0f2_part_0000 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0001 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0002 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0003 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0004 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0005 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0007 : Tree := (.leaf [o29x720])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0008 : Tree := (.split
    [o29x554,o29x320,o29x203,o29x545,o29x279,o29x125,o29x58,o29x563,o29x436] q29x0f2_part_0004
    q29x0f2_part_0005 q29x0f2_part_0006 q29x0f2_part_0007)
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0009 : Tree := (.leaf [o29x203,o29x723])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0010 : Tree := (.leaf [o29x200,o29x320,o29x434])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0011 : Tree := (.leaf [o29x200,o29x434])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0012 : Tree := (.leaf [o29x200,o29x723])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0013 : Tree := (.split
    [o29x554,o29x545,o29x721,o29x722,o29x583,o29x436,o29x406] q29x0f2_part_0009 q29x0f2_part_0010
    q29x0f2_part_0011 q29x0f2_part_0012)
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0014 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0015 : Tree := (.leaf [o29x554,o29x320,o29x203])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0016 : Tree := (.leaf [o29x554,o29x722,o29x583])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0017 : Tree := (.leaf [o29x583])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0018 : Tree := (.split
    [o29x545,o29x721,o29x724,o29x436,o29x725] q29x0f2_part_0014 q29x0f2_part_0015 q29x0f2_part_0016
    q29x0f2_part_0017)
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0019 : Tree := (.split [o29x319, o29x269, o29x108, o29x474,
    o29x354, o29x340, o29x327, o29x181, o29x196,
   o29x258, o29x380, o29x712, o29x713, o29x121, o29x560, o29x548, o29x714, o29x192, o29x534,
   o29x60, o29x24, o29x25, o29x715, o29x716, o29x717, o29x718, o29x676, o29x719, o29x147]
    q29x0f2_part_0003 q29x0f2_part_0008 q29x0f2_part_0013 q29x0f2_part_0018)
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0020 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0021 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0022 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0023 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0024 : Tree := (.leaf
    [o29x108,o29x545,o29x121,o29x548,o29x191,o29x60,o29x551])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0025 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0026 : Tree := (.split [o29x268, o29x354, o29x196, o29x258,
    o29x733, o29x192, o29x25, o29x436, o29x718,
   o29x734, o29x406, o29x725] q29x0f2_part_0022 q29x0f2_part_0023 q29x0f2_part_0024
    q29x0f2_part_0025)
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0027 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0028 : Tree := (.split [o29x319, o29x721, o29x724, o29x327,
    o29x181, o29x380, o29x726, o29x712, o29x713,
   o29x13, o29x714, o29x520, o29x679, o29x24, o29x715, o29x727, o29x728, o29x729, o29x716,
   o29x730, o29x266, o29x731, o29x732] q29x0f2_part_0020 q29x0f2_part_0021 q29x0f2_part_0026
    q29x0f2_part_0027)
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0029 : Tree := (.split [o29x254, o29x595, o29x657, o29x690,
    o29x691, o29x540, o29x692, o29x188, o29x693,
   o29x51, o29x694, o29x695, o29x696, o29x321, o29x323, o29x16, o29x697, o29x19, o29x698,
   o29x699, o29x700, o29x701, o29x702, o29x325, o29x306, o29x27, o29x703, o29x341, o29x352,
   o29x347, o29x704, o29x638, o29x29, o29x195, o29x705, o29x706, o29x707, o29x708, o29x709,
   o29x710, o29x711, o29x337, o29x142, o29x350] q29x0f2_part_0001 q29x0f2_part_0002
    q29x0f2_part_0019 q29x0f2_part_0028)
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0030 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0031 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0032 : Tree := (.leaf
    [o29x474,o29x190,o29x489,o29x548,o29x191,o29x429,o29x195])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0033 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0034 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0035 : Tree := (.split [o29x268, o29x354, o29x196, o29x258,
    o29x755, o29x549, o29x24, o29x727, o29x756,
   o29x704, o29x405, o29x99] q29x0f2_part_0031 q29x0f2_part_0032 q29x0f2_part_0033
    q29x0f2_part_0034)
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0036 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0037 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0038 : Tree := (.split [o29x650, o29x657, o29x540, o29x693,
   o29x723, o29x380, o29x712, o29x713, o29x13, o29x749, o29x750, o29x160, o29x359, o29x698,
   o29x699, o29x751, o29x752, o29x753, o29x707, o29x734, o29x406, o29x754, o29x649]
    q29x0f2_part_0030 q29x0f2_part_0035 q29x0f2_part_0036 q29x0f2_part_0037)
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0039 : Tree := (.leaf [o29x237])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0040 : Tree := (.leaf [o29x200,o29x759,o29x237])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0041 : Tree := (.leaf [o29x200,o29x150,o29x556])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0042 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0043 : Tree := (.split [o29x724, o29x190, o29x693, o29x704]
    q29x0f2_part_0039 q29x0f2_part_0040 q29x0f2_part_0041 q29x0f2_part_0042)
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0044 : Tree := (.leaf [o29x554,o29x724])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0045 : Tree := (.leaf [o29x554,o29x704])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0046 : Tree := (.leaf [o29x554,o29x150,o29x97])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0047 : Tree := (.leaf [o29x556,o29x724])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0048 : Tree := (.split
    [o29x200,o29x190,o29x693,o29x759,o29x237,o29x24,o29x99] q29x0f2_part_0044 q29x0f2_part_0045
    q29x0f2_part_0046 q29x0f2_part_0047)
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0049 : Tree := (.leaf [o29x760])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0050 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0051 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0052 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0053 : Tree := (.split [o29x200, o29x150, o29x556, o29x190,
    o29x613, o29x491, o29x428, o29x218, o29x99] q29x0f2_part_0049 q29x0f2_part_0050
    q29x0f2_part_0051 q29x0f2_part_0052)
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0054 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0055 : Tree := (.split [o29x650, o29x108, o29x474, o29x199,
    o29x343, o29x657, o29x268, o29x540, o29x354,
   o29x258, o29x206, o29x712, o29x489, o29x713, o29x13, o29x191, o29x750, o29x549, o29x174,
   o29x429, o29x757, o29x756, o29x352, o29x502, o29x753, o29x707, o29x405, o29x406, o29x758]
    q29x0f2_part_0043 q29x0f2_part_0048 q29x0f2_part_0053 q29x0f2_part_0054)
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0056 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0057 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0058 : Tree := (.split [o29x254, o29x595, o29x721, o29x327,
    o29x181, o29x735, o29x736, o29x737, o29x344,
   o29x651, o29x383, o29x695, o29x653, o29x696, o29x738, o29x423, o29x739, o29x388, o29x665,
   o29x494, o29x702, o29x740, o29x715, o29x741, o29x742, o29x743, o29x670, o29x676, o29x398,
   o29x648, o29x655, o29x744, o29x667, o29x745, o29x711, o29x746, o29x731, o29x747, o29x317,
   o29x725, o29x338, o29x407, o29x551, o29x748] q29x0f2_part_0038 q29x0f2_part_0055
    q29x0f2_part_0056 q29x0f2_part_0057)
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0059 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f2_part_0060 : Tree := (.split [] q29x0f2_part_0000 q29x0f2_part_0029
    q29x0f2_part_0058 q29x0f2_part_0059)

/-- Generated certificate tree. -/
noncomputable def q29x0f2 : Tree := q29x0f2_part_0060
theorem okq29x0f2 : (covered 29 dirs29 (0, 1, 3) (0, 1, 0) (1, 0, 1) q29x0f2 |||
  (sunMask% [
      "c08z17/204000002z79/1000404z17/202z64/4z34/1z364/8z46/4z50/20100000001z212/8z5",
      "5/4z46/10000102z56/200404z17/202z54/2z38/8z148/800004z4946/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
