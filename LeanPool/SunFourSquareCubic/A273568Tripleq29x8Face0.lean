/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMasks29
public import LeanPool.SunFourSquareCubic.A273568TripleMoves29
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq29x8 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q29x8f0` for the tripleq29x8face0 case. -/
noncomputable def q29x8f0_part_0000 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0001 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0002 : Tree := (.leaf [o29x8291,o29x7645,o29x7624,o29x8292])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0003 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0004 : Tree := (.leaf
    [o29x7645,o29x8293,o29x7624,o29x8294,o29x8292])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0005 : Tree := (.split [o29x7618, o29x7630, o29x7643,
    o29x7619, o29x7662, o29x8288, o29x8289, o29x7637,
   o29x8290, o29x7639, o29x8148] q29x8f0_part_0001 q29x8f0_part_0002 q29x8f0_part_0003
    q29x8f0_part_0004)
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0006 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0007 : Tree := (.leaf [o29x7630, o29x8297, o29x7624,
    o29x8150, o29x8298,
   o29x7639, o29x8299])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0008 : Tree := (.leaf
    [o29x7618,o29x7624,o29x8298,o29x7639,o29x7620,o29x8300])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0009 : Tree := (.leaf [o29x7618,o29x7630,o29x7619,o29x7639])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0010 : Tree := (.leaf
    [o29x8297,o29x7624,o29x8301,o29x8298,o29x7711])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0011 : Tree := (.split [o29x7627, o29x7643, o29x7645,
    o29x8293, o29x8294, o29x8289, o29x7665, o29x8295,
   o29x8296, o29x8080, o29x8290] q29x8f0_part_0007 q29x8f0_part_0008 q29x8f0_part_0009
    q29x8f0_part_0010)
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0012 : Tree := (.split [o29x8255, o29x8256, o29x8257,
    o29x8258, o29x7589, o29x7590,
    o29x7591, o29x8259, o29x8260, o29x8261, o29x8262, o29x7594, o29x8263, o29x7595, o29x7596,
    o29x7753, o29x7598, o29x8264, o29x8265, o29x7701, o29x8266, o29x7599, o29x7600, o29x8267,
    o29x7601, o29x7602, o29x8268, o29x7603, o29x8269, o29x8270, o29x8271, o29x8272, o29x8273,
    o29x8274, o29x8275, o29x8276, o29x7604, o29x7605, o29x8277, o29x8278, o29x7606, o29x7607,
    o29x7608, o29x8279, o29x8280, o29x8281, o29x7612, o29x7614, o29x7615, o29x8012, o29x8282,
    o29x8004, o29x7717, o29x8283, o29x8284, o29x8285, o29x7696, o29x8286, o29x8287]
    q29x8f0_part_0000 q29x8f0_part_0005 q29x8f0_part_0006 q29x8f0_part_0011)
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0013 : Tree := (.leaf [o29x7644, o29x7645])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0014 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0015 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0016 : Tree := (.leaf
    [o29x7590,o29x8293,o29x7593,o29x8314,o29x7655,o29x8148])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0017 : Tree := (.split [o29x7630, o29x8256, o29x8258,
    o29x7589, o29x7591, o29x7619, o29x8260, o29x8261, o29x7595,
   o29x8288, o29x7601, o29x8268, o29x7664, o29x8272, o29x7611, o29x8312, o29x8286, o29x8287]
    q29x8f0_part_0013 q29x8f0_part_0014 q29x8f0_part_0015 q29x8f0_part_0016)
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0018 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0019 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0020 : Tree := (.leaf [o29x7590,
   o29x7595, o29x7598, o29x8268, o29x8004])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0021 : Tree := (.leaf
    [o29x7646,o29x8317,o29x8318,o29x7619,o29x7673,o29x8319,o29x7660])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0022 : Tree := (.leaf
    [o29x7644,o29x7646,o29x8318,o29x8268,o29x8319])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0023 : Tree := (.leaf [o29x8318,o29x7673,o29x7660])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0024 : Tree := (.split [o29x8315, o29x8258, o29x7643,
    o29x7591, o29x7623, o29x8293, o29x8260, o29x7804,
   o29x8261, o29x8314, o29x7663, o29x8316, o29x7703, o29x8168, o29x8282] q29x8f0_part_0020
    q29x8f0_part_0021 q29x8f0_part_0022 q29x8f0_part_0023)
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0025 : Tree := (.split [o29x8302, o29x8291, o29x8255,
    o29x8257, o29x7632, o29x8259, o29x8303, o29x7633,
   o29x7634, o29x7594, o29x8304, o29x8305, o29x7753, o29x8265, o29x7635, o29x7701, o29x7599,
   o29x7636, o29x7637, o29x8306, o29x7602, o29x8307, o29x7665, o29x7628, o29x7675, o29x7638,
   o29x8270, o29x8271, o29x8273, o29x8274, o29x8308, o29x7639, o29x7608, o29x8279, o29x8309,
   o29x7615, o29x7626, o29x7640, o29x8310, o29x7717, o29x8283, o29x8311, o29x7642] q29x8f0_part_0017
    q29x8f0_part_0018 q29x8f0_part_0019 q29x8f0_part_0024)
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0026 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0027 : Tree := (.leaf [o29x8323, o29x7627])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0028 : Tree := (.leaf [o29x8291,o29x8323,o29x8305])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0029 : Tree := (.leaf [o29x8289,o29x7639,o29x7608,o29x8299])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0030 : Tree := (.leaf [o29x8323,o29x7627])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0031 : Tree := (.split [o29x8256, o29x8297, o29x7645,
    o29x7590, o29x7595, o29x7598, o29x8294, o29x8268, o29x8295,
   o29x8298, o29x7711, o29x8277, o29x7654, o29x8147, o29x8012, o29x7717, o29x7719, o29x8292]
    q29x8f0_part_0027 q29x8f0_part_0028 q29x8f0_part_0029 q29x8f0_part_0030)
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0032 : Tree := (.leaf [o29x8256, o29x8297,
   o29x7598, o29x8325, o29x8147])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0033 : Tree := (.leaf
    [o29x8315,o29x7673,o29x7634,o29x8314,o29x7639,o29x8282])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0034 : Tree := (.leaf
    [o29x8315,o29x8256,o29x7634,o29x7598,o29x7639])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0035 : Tree := (.leaf
    [o29x8315,o29x8297,o29x8326,o29x7673,o29x7634,o29x8268])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0036 : Tree := (.split [o29x8291, o29x8323, o29x7910,
    o29x7645, o29x7590, o29x8305, o29x7669, o29x7703,
   o29x8324, o29x7640, o29x7717, o29x7660, o29x7719, o29x8292] q29x8f0_part_0032 q29x8f0_part_0033
    q29x8f0_part_0034 q29x8f0_part_0035)
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0037 : Tree := (.leaf [o29x8176, o29x7607, o29x8327])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0038 : Tree := (.leaf
    [o29x8176,o29x7703,o29x7607,o29x7654,o29x7655])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0039 : Tree := (.leaf [o29x7630])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0040 : Tree := (.leaf [o29x7703,o29x7654,o29x8147,o29x7719])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0041 : Tree := (.split [o29x8291, o29x8256, o29x7645,
    o29x7590, o29x7595, o29x7598, o29x7669, o29x8268,
   o29x8307, o29x8295, o29x7639, o29x7608, o29x8300, o29x8299, o29x8282, o29x7717, o29x8292]
    q29x8f0_part_0037 q29x8f0_part_0038 q29x8f0_part_0039 q29x8f0_part_0040)
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0042 : Tree := (.leaf [o29x8328,
   o29x7847])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0043 : Tree := (.leaf [o29x8328])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0044 : Tree := (.leaf [o29x8012,o29x7717])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0045 : Tree := (.leaf [o29x8328,o29x7847])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0046 : Tree := (.split [o29x8323, o29x8256, o29x7910,
    o29x8297, o29x7645, o29x7590, o29x7673, o29x8305,
   o29x8325, o29x8268, o29x8298, o29x7667, o29x7711, o29x8147, o29x8292] q29x8f0_part_0042
    q29x8f0_part_0043 q29x8f0_part_0044 q29x8f0_part_0045)
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0047 : Tree := (.split [o29x7618, o29x8255, o29x8257,
    o29x8258, o29x7589, o29x7643, o29x7591, o29x8259,
   o29x7623, o29x8293, o29x8260, o29x7624, o29x8261, o29x7593, o29x7594, o29x8263, o29x7596,
   o29x7753, o29x8265, o29x7662, o29x7663, o29x7701, o29x8316, o29x7599, o29x8301, o29x7601,
   o29x7637, o29x7602, o29x7664, o29x7665, o29x8270, o29x8273, o29x8274, o29x8275, o29x7604,
   o29x8279, o29x7615, o29x7626, o29x8320, o29x8283, o29x8321, o29x8322, o29x8287] q29x8f0_part_0031
    q29x8f0_part_0036 q29x8f0_part_0041 q29x8f0_part_0046)
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0048 : Tree := (.split [o29x7558, o29x8227, o29x8228,
    o29x7560, o29x8229, o29x8230, o29x8231,
    o29x7561, o29x7562, o29x8232, o29x8233, o29x7563, o29x7564, o29x7565, o29x7566, o29x7567,
    o29x8234, o29x8235, o29x7568, o29x7569, o29x8236, o29x8237, o29x8238, o29x7570, o29x7571,
    o29x7572, o29x8239, o29x8240, o29x8241, o29x7573, o29x8242, o29x8243, o29x8244, o29x8245,
    o29x8246, o29x8247, o29x8248, o29x8249, o29x7574, o29x7575, o29x7576, o29x7577, o29x7578,
    o29x8250, o29x7581, o29x7582, o29x8251, o29x7583, o29x7584, o29x7586, o29x7587, o29x8252,
    o29x8253, o29x8254] q29x8f0_part_0012 q29x8f0_part_0025 q29x8f0_part_0026 q29x8f0_part_0047)
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0049 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0050 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0051 : Tree := (.leaf [o29x8328, o29x7847])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0052 : Tree := (.leaf [o29x8360,o29x8324])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0053 : Tree := (.leaf [o29x7847])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0054 : Tree := (.leaf [o29x8328,o29x7847])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0055 : Tree := (.split [o29x7709, o29x7710, o29x8357,
    o29x8257, o29x8297, o29x7645, o29x8326, o29x8260,
   o29x7956, o29x7564, o29x8203, o29x8268, o29x7676, o29x7674, o29x8358, o29x8359] q29x8f0_part_0051
    q29x8f0_part_0052 q29x8f0_part_0053 q29x8f0_part_0054)
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0056 : Tree := (.leaf [o29x8273, o29x8366, o29x8367,
    o29x8359])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0057 : Tree := (.leaf [o29x8368])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0058 : Tree := (.leaf
    [o29x8369,o29x8273,o29x8370,o29x8367,o29x8371])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0059 : Tree := (.leaf [o29x8369,o29x8244,o29x8370])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0060 : Tree := (.split [o29x7710, o29x8357, o29x8297,
    o29x8326, o29x8361, o29x8362, o29x8363, o29x7568,
   o29x7667, o29x7716, o29x8360, o29x7674, o29x7639, o29x8324, o29x8282, o29x8364, o29x8365]
    q29x8f0_part_0056 q29x8f0_part_0057 q29x8f0_part_0058 q29x8f0_part_0059)
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0061 : Tree := (.leaf [o29x7558, o29x7645,
   o29x7590, o29x8260, o29x8314, o29x7667])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0062 : Tree := (.leaf
    [o29x7558,o29x7710,o29x8361,o29x8314,o29x8282])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0063 : Tree := (.leaf
    [o29x7558,o29x8260,o29x7634,o29x8314,o29x7639,o29x8282])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0064 : Tree := (.leaf
    [o29x7710,o29x7645,o29x8361,o29x8203,o29x8359])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0065 : Tree := (.split [o29x7709, o29x8357, o29x8257,
    o29x8297, o29x8326, o29x7564, o29x8363, o29x8273,
   o29x8360, o29x8238, o29x8239, o29x8366, o29x7674, o29x8324] q29x8f0_part_0061 q29x8f0_part_0062
    q29x8f0_part_0063 q29x8f0_part_0064)
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0066 : Tree := (.leaf [o29x7709, o29x8374])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0067 : Tree := (.leaf [o29x7900,o29x8282,o29x8375,o29x8365])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0068 : Tree := (.leaf [o29x7709,o29x8357,o29x7564])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0069 : Tree := (.leaf [o29x7709,o29x8374])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0070 : Tree := (.split [o29x8372, o29x8297, o29x7645,
    o29x8326, o29x8361, o29x7593, o29x8362, o29x7667,
   o29x7716, o29x7676, o29x8360, o29x8366, o29x7674, o29x8324, o29x8373, o29x8358, o29x8367,
   o29x8359] q29x8f0_part_0066 q29x8f0_part_0067 q29x8f0_part_0068 q29x8f0_part_0069)
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0071 : Tree := (.split [o29x8302, o29x7700, o29x7910,
    o29x8228, o29x8258, o29x7643, o29x7591,
   o29x8259, o29x7673, o29x7623, o29x8293, o29x7594, o29x8229, o29x8231, o29x8349, o29x7753,
   o29x8232, o29x7661, o29x8294, o29x8265, o29x7563, o29x8350, o29x8316, o29x8351, o29x8352,
   o29x7599, o29x7565, o29x8353, o29x7665, o29x7703, o29x8270, o29x8354, o29x7704, o29x8274,
   o29x8275, o29x8157, o29x8168, o29x7705, o29x8355, o29x8356, o29x7615, o29x7626, o29x7735]
    q29x8f0_part_0055 q29x8f0_part_0060 q29x8f0_part_0065 q29x8f0_part_0070)
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0072 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0073 : Tree := (.leaf [o29x7632, o29x8260,
   o29x8239])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0074 : Tree := (.leaf
    [o29x8381,o29x8317,o29x7632,o29x7667,o29x7642])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0075 : Tree := (.leaf
    [o29x7646,o29x8317,o29x8382,o29x7632,o29x8260,o29x8239,o29x7642])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0076 : Tree := (.leaf
    [o29x8326,o29x8361,o29x8362,o29x7667,o29x8383])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0077 : Tree := (.split [o29x7558, o29x8258, o29x7643,
    o29x8259, o29x7673, o29x7623, o29x8293, o29x7634, o29x8229,
   o29x7753, o29x8380, o29x7661, o29x8273, o29x7639, o29x8283] q29x8f0_part_0073 q29x8f0_part_0074
    q29x8f0_part_0075 q29x8f0_part_0076)
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0078 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0079 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0080 : Tree := (.leaf [o29x8326, o29x7623, o29x7634,
    o29x8294, o29x8385, o29x8371])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0081 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0082 : Tree := (.leaf [o29x7617])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0083 : Tree := (.leaf [o29x8381,o29x8297])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0084 : Tree := (.split [o29x7710, o29x8368, o29x8228,
    o29x7643, o29x8382, o29x8259, o29x7673, o29x7743,
   o29x7661, o29x8362, o29x8353, o29x7727, o29x7667, o29x8354, o29x7639, o29x7732, o29x8384,
   o29x7705] q29x8f0_part_0080 q29x8f0_part_0081 q29x8f0_part_0082 q29x8f0_part_0083)
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0085 : Tree := (.split [o29x8302, o29x7700, o29x8357,
    o29x7910, o29x8318, o29x7591, o29x7594, o29x8230,
   o29x8349, o29x7670, o29x8376, o29x8314, o29x8265, o29x7671, o29x7564, o29x8316, o29x8351,
   o29x7715, o29x8352, o29x8377, o29x8378, o29x8379, o29x8234, o29x7665, o29x7628, o29x7703,
   o29x7568, o29x8270, o29x8271, o29x8274, o29x8275, o29x8360, o29x8238, o29x7740, o29x8324,
   o29x8168, o29x7741, o29x8319, o29x7615, o29x7656, o29x8282, o29x7735, o29x7659] q29x8f0_part_0077
    q29x8f0_part_0078 q29x8f0_part_0079 q29x8f0_part_0084)
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0086 : Tree := (.leaf [o29x7645, o29x8232, o29x7565,
    o29x7676, o29x8358])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0087 : Tree := (.leaf [o29x8302,o29x8368,o29x8382,o29x8282])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0088 : Tree := (.leaf
    [o29x8302,o29x8232,o29x7676,o29x8282,o29x8395,o29x8364])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0089 : Tree := (.leaf
    [o29x8368,o29x7645,o29x8396,o29x8232,o29x7676,o29x8282,o29x8365])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0090 : Tree := (.split [o29x8374, o29x8297,
   o29x8258, o29x7623, o29x7593, o29x7900, o29x7795, o29x8270, o29x7716, o29x7704, o29x8090,
   o29x8394] q29x8f0_part_0086 q29x8f0_part_0087 q29x8f0_part_0088 q29x8f0_part_0089)
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0091 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0092 : Tree := (.leaf [o29x8297, o29x7623, o29x7593,
    o29x8232, o29x7674])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0093 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0094 : Tree := (.leaf [o29x8357,o29x8297,o29x8232,o29x7674])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0095 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0096 : Tree := (.split [o29x8302, o29x8368, o29x8258,
    o29x8382, o29x8231, o29x7743, o29x7900, o29x8351,
   o29x8385, o29x7704, o29x8282] q29x8f0_part_0092 q29x8f0_part_0093 q29x8f0_part_0094
    q29x8f0_part_0095)
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0097 : Tree := (.leaf [o29x8313])
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0098 : Tree := (.split [o29x7700, o29x8372, o29x7910,
    o29x8228, o29x7643, o29x7591, o29x8259, o29x8326,
   o29x7673, o29x8361, o29x7745, o29x7594, o29x8349, o29x7746, o29x7661, o29x7747, o29x8265,
   o29x7563, o29x8362, o29x8350, o29x8316, o29x8352, o29x7599, o29x8386, o29x8353, o29x7648,
   o29x7665, o29x7727, o29x7628, o29x7703, o29x7667, o29x8387, o29x8156, o29x8274, o29x8360,
   o29x7639, o29x8383, o29x8324, o29x8168, o29x8384, o29x8085, o29x8388, o29x8389, o29x7705,
   o29x8390, o29x8356, o29x8373, o29x8088, o29x7615, o29x7626, o29x7706, o29x8391, o29x8375,
   o29x8370, o29x7735, o29x7748, o29x8128, o29x8392, o29x8393] q29x8f0_part_0090 q29x8f0_part_0091
    q29x8f0_part_0096 q29x8f0_part_0097)
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0099 : Tree := (.split [o29x8315, o29x7680, o29x7589,
    o29x7624, o29x7681, o29x8263, o29x8305, o29x8329,
   o29x7662, o29x7635, o29x7663, o29x8330, o29x8331, o29x8332, o29x8301, o29x8333, o29x8307,
   o29x8235, o29x7675, o29x7569, o29x8334, o29x8335, o29x8336, o29x8242, o29x8243, o29x8337,
   o29x8084, o29x7684, o29x8338, o29x7685, o29x8339, o29x8340, o29x8341, o29x7688, o29x7689,
   o29x7640, o29x7690, o29x8342, o29x8343, o29x7583, o29x7584, o29x8327, o29x7660, o29x8344,
   o29x7692, o29x7693, o29x7695, o29x8345, o29x7697, o29x7698, o29x8346, o29x8347, o29x7699,
   o29x8348] q29x8f0_part_0071 q29x8f0_part_0072 q29x8f0_part_0085 q29x8f0_part_0098)
/-- Generated certificate helper. -/
noncomputable def q29x8f0_part_0100 : Tree := (.split [] q29x8f0_part_0048 q29x8f0_part_0049
    q29x8f0_part_0050 q29x8f0_part_0099)

/-- Generated certificate tree. -/
noncomputable def q29x8f0 : Tree := q29x8f0_part_0100
theorem okq29x8f0 : (covered 29 dirs29 (4, 0, 4) (1, 0, 0) (0, 1, 1) q29x8f0 |||
  (sunMask% [
      "202z74/2z221/2z190/100100008z24/8z75/2z352/8z299/8z19/4z52/82z55/8z245/1z380/4",
      "01z16/4z54/20000400c1z29/c20001z71/183z24/80101040002z480/1z101/1z18/2z13/208z",
      "28/4100008z374/808z84/2z108/4z263/8z258/8z500/14z48/1z12/1z215/4z729/4z476/8z1",
      "3/48z92/1z66/140002z36/2z119/8z217/8z652/2z434/8z107/5104z65/88200001040000000",
      "001z624/8z182/1z108/22z54/10000000004z184/1z265/101z68/8z64/8z33/8z37/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
