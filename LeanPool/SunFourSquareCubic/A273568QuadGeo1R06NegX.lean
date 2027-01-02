/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R06Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R06Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R06.NegX
/-- Packed bitset 0 in the quad geo1r06neg x certificate. -/
noncomputable def certificateQuadGeo1R06NegXMask0 : Nat := sunMask% [
  "8fa8f8f9a9f8bfaff9bfaefa8bfcfcfba8fcffffffffbafe89f8f889acf9f9a8f8f9a8f899bdfdf9aff889",
  "bff889f8fbffffff89b8f899bdfdf9bdfdbbbfff99bdfd9bbdfdfbbffdfffffffbbfffdbfdfd99fffdf9bd",
  "fd99bdfdfffffffbbffd99bffd99bdffffbfffd9bdfd8ffff8fff8f8bffff98ffcf8fffcf8fff8fcfffdff",
  "fffafe8ff8f8fffdfffff8fa8ff8f89ff9fdg12/8ff8fe8ff8f88ff8f8c8f8f8f8f8fcf8effdc8fcf8caec",
  "f8fbe8fcddfdfdfefafec8f8fff8ecf9f8e8f8ecedfcd9f9fdc8eff8c8f8fec8e8faffffffc9e8f988a8ff",
  "f8a8fcbaaff988acf8aaacfaffffffddfdfdfafafff8f8f888acf9f8a8f8b9b9f99fb9fdffffff88bcf888",
  "affa8ffcffabaffac8a8fffaa8f8f8aff9ffffffcfacf8faaafefdfdfdfabafec9fcfac8acf9f8aaf8d8a8",
  "fafbbbffc8aff8c9b8f8dfb9fbcfa8f8cfa8f8aabafef8a8feb9affd9ffcfccefcfcfbaeffddfdfdfebbfe",
  "98f8fcc8acfdf9b9fd88a8fc99b9fd8aaffc88bcfcffffff8fa8fc8da8ffc8a8f9fcedfdb8aff988acf9ce",
  "ecfdfaf8fdddfffdfbbaff8ff8f9a8acfdf8a8fbffffffbbbbff88aff9a9b8fdaaa8fb8faaf9f9f8f9cffc",
  "fcfff8ffbffff99ffdffaffef8fffcfcdffdfdfffafe8ffaf88ffef9fff9f98ff8f89ff9fd8ffffc8ff8ff",
  "8ff8faaffafa8ff8f88da8fcf9a8f8b9aff98dfcff8bacf8ffeefcddfdfdfbfafe89f8f8fffffff9a8f889",
  "a8f899f9fdffffff99b9f98da8fa8fe8f889a8f8ffbdf9fdbff9bdbff99dfdf9bfbffbffb9fdddfdfdffbb",
  "ff9df9f99dbdfbfdb9f99db9ff9db9fdddfff99db9f99db9fb9fbbf99dbffdfbfbfbf9fffbbdfffbf9fdff",
  "dffdg11/dfffbffff99f9fbbbfffbfff9fb9ff9fb99ffff99ffff99fdfb99f9ff9ff9fbfdfdffc8fff8f8f",
  "9f8f8aff9ccedfccaadf9faa9feddfdfdfabffec8fff8g12/c9a9ffdbbdffc8afffc8b9f9d9b9fbdfa9f8c",
  "9a9f8eaeafafaaafafffffffaaefaaaaefafaaefeg12/affafeaaaefbfaaffaaabafebbbbffaabffaaafff",
  "affffffafaafaabaafafffffffcecfcfceffdffffffceecfcfefcfcfffffffefefeffffffccecfdfcedffc",
  "cecfcddfdfdffffffecfcfcddfdffefecfefdfdfd88aaf8f8a8f8b8aff9ccedfc8aacf8faacfcddfdfdfab",
  "fff88f9f899bdf9ffffff88eaf899f9fd99bff9c8b9f88ca8fa9ffff9fbeffa88a9f8fcaff8b8aff9ccedf",
  "cfffffffaa9fcfffffffabffeg13/8adf8ffffffddfdfdaaaffaaabbff88a9facfabf8ffffff88a8fffcec",
  "fcb8aff9f8acf88eadf9fea8fcddfffdfabafe9af8f888adf9f9bdf9ffffff9bbdfdg13/9a8fa9fa8f9f9a",
  "ffafffffff9bdf9b9bff999bdf99bbdfdfbbffdddfdfdfbbfff99fdffb9bdf9f9bdf999bdfd9fbffd99bff",
  "9bbbfff99bdfb9fbdf99dbdf9g108/"]

/-- Packed bitset 1 in the quad geo1r06neg x certificate. -/
noncomputable def certificateQuadGeo1R06NegXMask1 : Nat := sunMask% [
  "2f32fa22f2fa2f22ff2263fa7777ffaffaffaaa3faffffffae6ffa2223faf676feffffff2f22fa6e66feea",
  "affa22affaf2f3ff2223fe2fb2faaabafe2632ff2373fa7777ffbfbefeb333ffeffbfa6e7ffaf633ff6676",
  "fea23ffa6f76fe2232fa72f2fafffffff232fa2233feaf22fa23f2fa63a3ff2363fa7f77ffafbafef323fa",
  "afbafa2f6ffaffffffeffefe232ffa2f2afa27a2faf322faf7e6fef322fa6322fe3f77fb2362faf262ff2a",
  "73fa777fffeffafeb373fbaf72ff2e6ffa2263faeefefe226ffa2fe2faffffff6f62ffaae2faf26afa6a72",
  "fe6f26faf222fa6222ff6263faffffffffbafee233ffef32fafe6ffafeabfa6677fe6f2ffa6f22fa6f22fa",
  "6222fe62e2ffffffff622ffeff22fff22ffff222fffff7fffff7ffffbaffff23ffff32fffe6ffff223fff6",
  "76g10/a2fff222fff222fff2b2fff222ffffffff6f77fe6677fee777ff667fffffffffeffffee677feef7f",
  "feeefffe6677feffffffef7ffe6f77fe6677fe6777fe66f7fefffffe667ffe2f32ff2322ff23f2ff2f63fb",
  "7777ffbfbaffa323fbef32fb2f7ffb2323ff6776ff232ffb2f22fb3b37fb6362fb23a2fbffffff23b2ff7f",
  "6ffeff67fe7666ff76e7fe7777fffffefefeeffeff76fe7e6ffe7667ff7676fe776fff7f66fe76f6fe767f",
  "fe76e6fef66efe7666fe6fefffefeeff66e6ffeeeffffff7ffeffffff7f7ffffffff7eefff6ff7ff66ffff",
  "66ffffffe6fff6e6ff7ff7ff66f6fff6e6ff66e7fffff2fff333fff22afff26bfff777ffffbafffa2bffff",
  "33fffe6ffff6f7fff676fff23fffff66fff222fff222fff2a2fffaaafff2f2ff6f22fa7232fa6222ffffff",
  "ff7777ffefbaffe223faff3bfb6e6ffa72f3ff6676ffffffff6f22fa6222fa6222fa72a2faf222fb6666fe",
  "6f67feffffff66f7ff6e67fe7777ffeffffee677feef7ffe6e6ffe6667fef67ffe666ffe6f67fe6677fe76",
  "67fe66e7fef667feeefffeg108/3f2ffa2226fag18/afbffeffffffaf36fa2e6ffa3337fb7777ffaaaffa2",
  "f27fag12/22a6faf32efaaafefe3f33fb22f2faa622ff2267fa777fffafbafeb267fabf32fa2e6ffa2f23f",
  "ae677feffffff6f67feffffff6faffa6fa2faf662faffffff3f33fbg12/3373fbffffffbfbbffb333fbbf3",
  "3ff3f7ffbffffff7777ffffffff3ff7fb3333fb7f77ff77f7fffbb3fb3b33ff2f22fa222afa2226ff6667f",
  "e7777ffaffffea223faaf33fa2e6ffa3337fb6676ff666ffeffffff222afbefaffb32a2faf66fff2326fe2",
  "f26ff232fff232fffffffff7777ffafbffea367faafb6fa2f6ffa3337fbe7f7fe23fffaffffff63f6fa632",
  "6fa67e6fef726fa2366feafaafaabaafbfabaffaaebfag12/aaabfaafbbfaffffffafabfaeefefeaaaffea",
  "faffaaabafeeaaafafffffffaaafaaaafff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g2160/"])
private noncomputable def m2 : Nat := certificateQuadGeo1R06NegXMask0
private noncomputable def m3 : Nat := (sunMask% ["g2160/"])
private noncomputable def m4 : Nat := (sunMask% ["g2160/"])
private noncomputable def m5 : Nat := (sunMask% ["g2160/"])
private noncomputable def m6 : Nat := (sunMask% ["g2160/"])
private noncomputable def m7 : Nat := certificateQuadGeo1R06NegXMask1
private noncomputable def m8 : Nat := (sunMask% ["g2160/"])
private noncomputable def m9 : Nat := (sunMask% ["g2160/"])
private noncomputable def m10 : Nat := (sunMask% ["g2160/"])
private noncomputable def m11 : Nat := (sunMask% ["g2160/"])
private noncomputable def m12 : Nat := (sunMask% ["g2160/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [5501]
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-2, 1, 1) (0, 1, 1) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 18 20 m1 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c2 : List Nat :=
  [6, 13531, 46020, 5547, 55429, 18777, 18814, 134776, 46121, 31544, 96615, 49638, 24169, 46223,
    13747, 13914, 23965, 49299, 134182, 19435, 5730, 5751, 17343, 33944, 71962, 13707, 90515, 419,
    53207, 120818, 33987, 124702, 101397, 34025, 153718, 72039, 49406, 81840, 49427, 125629,
    101381, 60667, 49720, 14200, 39693, 14120, 105210, 96832, 39544, 6900, 30907, 150121, 92196,
    19926, 17988, 6763, 23783, 29878, 63093, 1088, 54685, 49325, 30750, 191059, 193249, 666,
    59846, 62625, 31777, 19720, 1250, 47160, 34332, 19729, 34534, 207644, 62410, 130938, 34477,
    54052, 95265, 6494, 52885, 49685, 39044, 29859, 130805, 838, 22040, 1604, 14548, 96872, 91323,
    23935, 33598, 53051, 190513, 87424, 40389, 92612, 145848, 68714, 14462, 131191, 90556, 199085,
    22711, 165362, 2403, 1774, 109198, 42107, 195817, 20554, 24573, 194328, 119805, 86786, 34584,
    31990, 49801, 77939, 154311, 15062, 56228, 24549, 20132, 124961, 120036, 7732, 53451, 1859,
    51316, 85905, 105512, 79410, 154197, 8367, 56761, 20691, 47052, 63459, 178134, 81545, 96284,
    130014, 32724, 155061, 102484, 20409, 9398, 64331, 188931, 170842, 136127, 61573, 73641, 9451,
    1660, 76807, 76909, 126965, 49584, 73204, 92700, 41079, 91347, 150909, 110832, 68970, 99030,
    26724, 41844, 159520, 66252, 21678, 135178, 150803, 41306, 186667, 189741, 82301, 82328,
    164815, 163162, 170997, 99141, 73483, 69036, 20947, 134468, 121402, 26924, 102379, 64226,
    54999, 139429, 104017, 67895, 73590, 41614, 2981, 8228, 166397, 72876, 153807, 22933, 91678,
    113980, 36156, 66473, 141153, 36164, 30280, 67306, 64114, 41367, 63706, 104002, 41407, 141906,
    154400, 82342, 121418, 24768, 86255, 19169, 36328, 191761, 169116, 127953, 194148, 42339,
    204100, 9764, 99209, 42564, 102588, 174660, 71156, 42615, 42636, 183841, 190747, 202756,
    69874, 210953, 116313, 10114, 161682, 196724, 71287, 222069, 176043, 103559, 174997, 99595,
    204638, 60262, 217118, 217134, 123236, 114943, 132473, 201453, 173638, 208548, 196008, 193647,
    50695, 202530, 191812, 106780, 77539, 156251, 187757, 144764, 90257, 138274, 55291, 74063,
    4128, 80848, 144557, 123420, 28273, 74217, 185197, 172417, 144245, 33055, 74235, 191157,
    129705, 79667, 10936, 212267, 201243, 219244, 50066, 186913, 19252, 112807, 163843, 167267,
    146947, 16428, 219138, 211307, 117143, 192723, 104220, 217882, 11371, 187840, 104253, 4844,
    158917, 50163, 28726, 220491, 217558, 120390, 107317, 115381, 213762, 130663, 190178, 58418,
    58447, 196139, 167343, 120438, 152052, 182352, 91144, 208804, 4994, 196234, 192362, 204443,
    163988, 120478, 173711, 176454, 94345, 37802, 193113, 143084, 81046, 175226, 183170, 149136,
    188493, 181545, 5189, 133380, 129104, 160691, 5205, 133437, 222094, 130685, 117445, 100419,
    147294, 201337, 182530, 211494, 58891, 140467, 179074, 141409, 75633, 177929, 147393, 136352,
    222102, 5344, 133635, 208177, 5396, 29169, 138867, 94607, 216089]
private theorem eq2 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-2, -1, -1) (0, 1, 1) c2 =
  m2 := by decide +kernel
private noncomputable def c3 : List Nat := [5497]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-4, -1, -1) (0, 1, 1) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [5497]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-4, -3, -3) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat := [5501]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-4, -1, -3) (0, 1, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [5497]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-4, -3, -1) (0, 1, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [23502, 13531, 13584, 25139, 94614, 49217, 125, 13669, 62541, 55660, 78102, 49246, 29725, 80626,
    23755, 33954, 50859, 22574, 5715, 13641, 90783, 136431, 70711, 29804, 60994, 140035, 62845,
    129905, 55478, 124991, 6763, 92314, 52907, 171675, 50887, 181615, 136982, 81840, 94705,
    125629, 39675, 188755, 30796, 131020, 34700, 24332, 97543, 39044, 158176, 162252, 175557,
    39208, 191059, 97598, 38912, 33987, 53238, 67691, 150036, 35020, 54052, 17737, 39302, 30907,
    191964, 61170, 34366, 72293, 6069, 1077, 147786, 49660, 6053, 96856, 153259, 17480, 898, 855,
    1088, 892, 35036, 97654, 67633, 6020, 96832, 34654, 31928, 47685, 207118, 72693, 135801,
    14716, 67667, 47170, 46310, 31990, 33309, 47228, 92537, 92651, 111708, 105290, 161132, 80317,
    46698, 40585, 155596, 20161, 121794, 53273, 77992, 22367, 115306, 63215, 68543, 26659, 7115,
    70895, 155397, 111909, 1355, 149961, 143664, 63123, 7237, 42107, 103949, 35195, 46954, 129950,
    115649, 78000, 40309, 99030, 36504, 26765, 105993, 219765, 42204, 131793, 51839, 135092,
    158439, 209048, 118251, 8766, 105938, 90202, 26509, 30078, 131579, 137547, 176787, 15412,
    101975, 104017, 52576, 27521, 124200, 51656, 49833, 26678, 86633, 148041, 41089, 36385,
    146062, 147947, 51681, 35379, 142009, 18176, 121351, 130014, 36104, 79393, 64082, 57398,
    54940, 129963, 2807, 54954, 153845, 2196, 105917, 131503, 110484, 121378, 141920, 186750,
    27279, 171208, 41557, 73061, 17694, 52870, 139967, 159570, 35633, 61573, 19169, 63839, 87498,
    7548, 35893, 9026, 62175, 144970, 159476, 57066, 7975, 63919, 111986, 35950, 36156, 148736,
    141153, 9245, 176136, 64130, 8081, 158760, 137206, 105553, 139429, 105790, 66557, 186171,
    181668, 169124, 197152, 146104, 197169, 42306, 149673, 169199, 87986, 102547, 191392, 197234,
    99226, 88024, 9954, 64670, 202854, 132158, 132170, 217490, 157668, 158232, 181943, 68216,
    214905, 146360, 99313, 137934, 137950, 42691, 42762, 193295, 213498, 222126, 165973, 165683,
    196711, 209155, 120286, 213669, 71276, 186516, 99438, 217374, 207188, 217380, 222133, 191456,
    216924, 217134, 181271, 116452, 16130, 169423, 192537, 203105, 157706, 195996, 54293, 110227,
    91902, 28047, 212366, 203780, 189056, 10468, 90372, 44189, 74986, 196922, 92186, 11712,
    133204, 32357, 37761, 31418, 133292, 180049, 16521, 117264, 194863, 145615, 94409, 159312,
    199377, 218876, 178997, 209712, 12121, 117403, 179047, 190336, 207309, 186343, 104332, 12281,
    22286, 58896, 90451, 52282, 152392, 100609, 138867, 58950, 194958, 187103, 152435, 70320,
    29217, 219344, 108312, 185805, 196681, 199477, 89677, 204093, 143474, 194161, 33553, 38487,
    209427, 175701, 162656, 200298, 210998, 52408, 77770, 45563, 216554, 220579, 148604, 29497,
    143576, 136402, 202742, 13099, 217434, 215123, 103181, 66963, 13211, 108520, 174395, 207406,
    147761, 84836, 101053, 113657, 170547, 54488, 122618, 195653, 192378, 139230, 207696, 214874,
    188098, 173835]
private theorem eq7 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-2, 1, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat := [5501]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-4, 3, -1) (0, 1, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat := [5501]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-4, 1, -3) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [5501]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-4, 3, -3) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [5501]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-4, 1, -1) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [5497]
private theorem eq12 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-2, -1, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 20 m12 maskTab R06.flagTab = true := by decide +kernel

private theorem done1 : Certified 17 19 dirs17 dirs19 (3,0,1) (-2,1,1) (0,1,1) R06.union m0 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq1
    sp1
private theorem done3 : Certified 17 19 dirs17 dirs19 (3,0,1) (-4,-1,-1) (0,1,1) R06.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (3,0,1) (-4,-3,-3) (0,1,1) R06.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (3,0,1) (-4,-1,-3) (0,1,1) R06.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (3,0,1) (-4,-3,-1) (0,1,1) R06.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (3,0,1) (-2,-1,-1) (0,1,1) R06.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (3,0,1) (-4,3,-1) (0,1,1) R06.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (3,0,1) (-4,1,-3) (0,1,1) R06.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (3,0,1) (-4,3,-3) (0,1,1) R06.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (3,0,1) (-4,1,-1) (0,1,1) R06.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (3,0,1) (-2,1,-1) (0,1,1) R06.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done12 : Certified 17 19 dirs17 dirs19 (3,0,1) (-2,-1,1) (0,1,1) R06.union m0 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq12
    sp12
private theorem done0 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,0,0) (0,1,1) R06.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done7
    done12

theorem complete : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,0,0) (0,1,1) R06.union 0 :=
  done0

end Sun273568.Quad.Geo1.R06.NegX
