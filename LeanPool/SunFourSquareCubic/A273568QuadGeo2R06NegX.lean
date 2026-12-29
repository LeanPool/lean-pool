/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R06Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R06Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R06.NegX
/-- Packed bitset 0 in the quad geo2r06neg x certificate. -/
noncomputable def certificateQuadGeo2R06NegXMask0 : Nat := sunMask% [
  "afaff8ffaffcbfaffbefeffcafaff8fffffcfffffdffffffaffff8bfaff9ffeffcafaff8bfbffdafaff8af",
  "bff8ffaffaefeffcffeffe88acf8f8acf8bafffb88acfffffffffaadfcfdfdfdfabffe99fdf988acf9ffff",
  "ff89aff8ddfdfdaaaffa88bef888acfa8facf889acf8aaaafafeeffebbbffbaaeeffaabffafabefeffffff",
  "fabbfeaafafaaaaefbfaaafaaaaafabbbbffffffffbbbbfbeefefeefeffeabaafae8abf8faaaf8f8aff9c8",
  "fefceaaefafafafcfffffffabafecafbf8eaaefbfceefdc8aaf8dfbbffccaffcfffffff8bafbcfeaf8c9aa",
  "f8b8eaf8f9bbf9f8aff9a8aef8faaefafeeefcfdfffdfabafea8fafaa8aff9f9bbf9a8aafcffbbfda8affc",
  "f8bff8a8aafaaffaf8bbaefaeaaefafcacf8bcaff9ffffff8bacf9ffb9fddffdfdfabafe88f8f8ffffffff",
  "f8f888a8f899f9fd99bfffc8b8f88facfa8fa8f889a8f888abfef9f9fbb8affb88adfa8aadfafffdffddfd",
  "fffabbfe88f9ff88adfbffffff98affa99f9ff88affbaef9faf8abfa8fadff89a9fa98a8f8fcecfdb9aff9",
  "b8acf89aadf8faaafffdfdfffffffffcf8f998acf9fffdfd98a8f8fffffff8bffabffafa99f8fadfaaf899",
  "acf888a8f8f8a8f8feeffd89acf88facfafaaafeddfdfdfafafec8f8f88faff9f9a8f8g12/88aff888baf8",
  "88a8fa9fa8fc8fa8f8fffffff8a8f8f8aff9c8adf8caacf8feecfcddfdfdfabaffffffffccacfbffffffc8",
  "e8f8d9b9fdc8fff8c8b8f8c8a8faefa8ffd9a8fcaafffffaf8ffffffffcafcff8afcfffaf8ffdffdffffff",
  "ff8af9ff8afcffffffff8af8ff9bf9ff8affff8af8ff8af8ff8ff8ff8bfeff88e8f8ffe8fcb8eff98aecf8",
  "aaeefaffe8fcdffdfdfefafe8ff8f8f8fcfbfeeafa88e8f899f9fd88eff889fcfcafe8fa8ff8f8afeafa88",
  "abf8faa8f8b8affdffffff8abcfffaaafeddfdfdfabafeeffcfcaaaefbfca8f888b8f8b9bffdfffffff8fa",
  "f888a8facfe8f8cba9f8bbbbfbfbbbfbbbaffbffffffabeefffbaffefffffffbfafeabfafaabaefbffffff",
  "abaafabbbbffffffffebbafaabaaffafaafaabbafa88a9fbf9b9f9ffffffa8acf9ceecfdfbb9fdddfdfdfe",
  "feff98f8f988bcf9f9a8fb88a8f999b9fd88eff988b8f988a8fb8fa8f9ebabffddaff8fbaffab9aff999bf",
  "f89bfff9ffffffddfffdfbbffef9fff899afffffaffb99aff899fffff9aff899fff8ffffff9faff899aff8",
  "88aaf8fcacf8fffffd88acf8caacf9ffb8fcfffffffffefe98fcf8a8acf9f8a8f8f8a8f899b9fddcfffcaa",
  "bafaf8a8fadfb9f989a8f888f8f8f8e8f8bbeffb88eef8ffffffffe8fcddfdfdfbfbff99fff999fdf9f8ea",
  "fag12/88eff888f8f888effaafeafa89ecf888aaf8f8a8f9b8eff999bdf98aacf8faa8fcddfdfdffbafe88",
  "f8f8cfacf9fcedff9bbdfb9bf9fd89aff899b9fbccecfe8fa8f889f8f888a8f8f8a8ffbaaffb88acf89aac",
  "f8faaafcddfffdfabefe88f8ff88adfff8a8ff88fffc9fb9fdcceffe88baf888affbcfedfdededfcaeeafe",
  "ffeffabefffbaeeffaaeeefaffeafefffffffefefeaefffaaeeefbfeefffaefafaffffffaefffaeefefeae",
  "eafaafeafbbffbfbb8aefffdbbfdg11/dfffffffbaefcfdfffffefeffb8fafdb9aefdf8aafef9bbfdb9bbf",
  "dbaaffefffffff9bbffffaafcb9bafcfffffff8affbb8aff9afaff9fbaffbfffffdfdfffdfabfff88fff99",
  "8aff9fcefff88afffddfffd88bffd88fff9a8affbafaff9a9afffcefffefafffabbfffb9afffacefffefaf",
  "fffdffffffaffff8afffa8afffffefffecafffb9bffff8afffa8afffa8affff8ffffa8bfffa"]

/-- Packed bitset 1 in the quad geo2r06neg x certificate. -/
noncomputable def certificateQuadGeo2R06NegXMask1 : Nat := sunMask% [
  "afaff8ffaff8bfaffbefeffcafaff8fffffcfffffdffffffaffff8bfaff9ffeffcafaff8bfbffdafaff8af",
  "bff8ffaffaefeffcffeffe88acf8f8acf8bafffb88acfffffffffaadfcfdfdfdfabffe99fdf988acf9ffff",
  "ff89aff8ddfdfdaaaffa88bef888acfa8facf889acf8aaaafafeeffebbbffbaaaeffaabffafabafeffffff",
  "fabbfeaafafaaaaefbfaaafaaaaafabbbbffffffffbbbbfbeefefeefeffeabaafae8abf8faaaf8f8aff9c8",
  "fef8eaaefafafafcfffffffabafecafbf8eaaefbfceefdc8aaf8dfbbffc8aff8fffffff8bafbcfaaf8c9aa",
  "f8b8aaf8f9bbf9b8aff9a8aef8faaefafeeefcfdfffdfabafea8fafaa8aff9f9bbf9a8aaf8ffbbfda8affc",
  "f8bff8a8aafaaffaf8bbaafaaaaafaf8a8f8b8aff9ffffff8bacf9fbb9fddffdfdfabafe88f8f8ffffffff",
  "f8f888a8f899f9fd99bfff88b8f88fa8fa8fa8f889a8f888abfaf9f9fbb8affb88adfa8aadfafffdffddfd",
  "fffabbfe88f9ff88adfbffffff98affa99f9ff88affbaab9faf8abfa8fa9ff89a9fa98a8f8fcecfdb9aff9",
  "b8acf89aadf8faaafffdfdffffffffb8f8f998acf9fffdfd98a8f8fffffff8bffabffafa99f8fa9faaf899",
  "a8f888a8f8f8a8f8feeffd89acf88facfafaaafeddfdfdfafafe88f8f88faff9f9a8f8g12/88aff888baf8",
  "88a8fa9fa8fc8fa8f8fffffff8a8f8f8aff9c8adf8caacf8feecfcddfdfdfabaffffffffc8acfbffffffc8",
  "a8f8d9b9fdc8fff8c8b8f8c8a8faefa8ffd9a8fcaafffffaf8ffffffff8afcff8afcfffaf8ffdffdffffff",
  "ff8af9ff8afcffffffff8af8ff9bf9ff8affff8af8ff8af8ff8ff8ff8bfaff88e8f8ffe8f8b8eff98aecf8",
  "aaeefaffe8fcdffdfdfafafe8ff8f8f8fcfbfaeafa88e8f899f9fd88eff889f8fcafe8fa8ff8f8afeafa88",
  "abf8faa8f8b8aff9ffffff8abcfffaaafeddfdfdfabafeeffcfcaaaefbf8a8f888b8f8b9bffdfffffff8fa",
  "f888a8fa8fa8f88ba9f8bbbbfbfbbbfbbbaffbffffffabaefffbaffefffffffbbafeabfafaabaefbffffff",
  "abaafabbbbffffffffabbafaabaaffafaafaabbafa88a9fbf9b9f9ffffffa8acf9ceecfdfbb9fdddfdfdfe",
  "feff98f8f988bcf9f9a8fb88a8f999b9fd88aff988b8f988a8fb8fa8f9ababff99aff8fbaffab9aff999bf",
  "f89bfff9ffffffddfffdfbbffef9fff899afffffaffb99aff899fffff9aff899fff8ffffff9faff899aff8",
  "88aaf8f8a8f8fffffd88acf88aacf9ffb8fcfffffffffefe98f8f8a8acf9f8a8f8f8a8f899b9fddcfffcaa",
  "bafaf8a8fa9fb9f989a8f888f8f8f8e8f8bbeffb88eef8ffffffffe8fcddfdfdfbfbff99fff999fdf9f8ea",
  "fag12/88eff888f8f888effaafeafa89e8f888aaf8f8a8f9b8aff999bdf98aacf8faa8fcddfdfdffbafe88",
  "f8f88facf9fcedff9bb9fb9bb9fd89aff899b9fbccecfe8fa8f889f8f888a8f8f8a8ffbaaffb88acf89aac",
  "f8faaafcddfffdfabafe88f8ff88adfff8a8ff88fff89fb9fdcceffe88baf888affbcfedfdededfcaeeafa",
  "ffeffabefffbaeeffaaeeefaffeafefffffffefefeaefffaaeeefbfeefffaefafaffffffaefffaeefefeae",
  "eafaafeafbbffbfbb8aafff9bbfdg11/dfffffffbaafcfdfffffefeffb8fafdb9aefdf8aafeb9bbfdb9bbf",
  "dbaaffeffffffb9bbffffaafcb9bafcfffffff8affbb8aff9afaff9fbaffbfffffdfdfffdfabfff88fff99",
  "8aff9fcefff88afffddfffd88bffd88fff9a8affbafaff9a9afffcefffefafffabbfffb9afffacefffefaf",
  "fffdffffffaffff8afffa8afffbfefffe8afffb9bffff8afffa8afffa8affff8ffffa8bfffa"]

/-- Packed bitset 2 in the quad geo2r06neg x certificate. -/
noncomputable def certificateQuadGeo2R06NegXMask2 : Nat := sunMask% [
  "2f22fb2222ff666fff6667ff7777ffeffeg10/32fbeeeffb222bfbffffff222ffb2faafbffffff6223fb22",
  "affbfaaafb2222ff3f23fa222afa2623ff2a63faffffffffbbffa363faff32feff7fff2223fa6676fe373f",
  "ff2f22fa2f22fa6222fa2fa2faf766feaaaafe2ff2fa2222fa22f2ff22f7fa777fffafbbfea623faaf3afa",
  "aeeffa2223faf676fe33bffb2ff2fa223fff7b37fb22effaf377fb222afe2f62fa222afa2222fff363fa77",
  "77ffffbafea223faaf32fa2e6ffb6667fee676ff622ffa3ff7fbe6e7fe6222ff33b3fbf222fa66e6fe7f7e",
  "fe2efbfa2e7aff6e7bfa7fffffbffbffffffffef3bfaffffffff7fff6e7efeaebffa2fbafa6f7efe6e3afe",
  "6ffefeff3afaffffffffaffbbabafbbaafffbaebfbffffffbfbbffbaabfbffbafbbeefffbaaffbffffffba",
  "afffbffffbbaaafffeeeffbaaafbfaeafbbbbbffafafffb3bfffa2afffa2fffff7ffffafffffb3bfffafff",
  "ffeeefffa6afffe6ffffa2afffbfbfffa3efffe2afffa2fffff2afffa2afff2feffaffffff226fff266ffa",
  "7f7fffaffffeefeffaff7fff2e6ffafa6ffa777fff227ffe3ffffb22fffa6afffa2aeffafa6ffa226fffef",
  "eefeeeeefeeaaaffeaebfaffffffefbaffeafbfbefbffaeeeffaffffffeefefeg12/eaaafaeaaafeeafafa",
  "faaafaebaafeaf22fa222efafb33ffaaebfa7777ffafbafea2f3feafbafa2e7ffaffffff6e7ffeffffff3f",
  "22fa2222fee326fa22a2faf322fb2f2affefaffa772ffa6f2fff66fffa777fffefbffee66fffffffff6e6f",
  "fa662ffe66ffff6f2ffaffeffa662ffa662ffafffffff62ffa662fff6f66fe22e6fa2662ff2263fe7777ff",
  "bffbffb373fbef76feffffff2a63fa6676fe226ffb6fe2fa2262faebfefa22e2faf262fa2262fe2f22fag1",
  "2/33e3fa7777ffaffafea323fabf33fb2f6ffa2327fa6776fe232fffffffff2322fb6732fa23a2fafbf2fa",
  "2322fe2f22fa2222fa2322fff26ffa7777ffafbafff2a3faafbafabf7ffb6223faffffff222ffa6f22faff",
  "fffff222fa22a2faf632fa222afeff32fb2222fbf222ff2fe3fff777ffbfbaffaaabfbff32fb2e6ffba223",
  "fb6676ff222ffbbfaafb2222fbfaaafbfaa2fbf222ff6233ffaff2ffaaffffa2f6ffa2f3fff7f7ffffffff",
  "a2f3ffaff2ffffffffa3f3ffe6f6ffa2g10/a2f2ffe2fbffa2f2fff2f2ffa2f2ff2f23fa2223fa6667ff22",
  "63fa7f77ffafbffeffffffaf37faaeefff22f3fa7777ffaaaffaffffff622ffa6223fa22a3faf223fa222b",
  "feff3ffafa2ffafa2ffffe6ffaff7g10/a2ffaff3ffffeeffafb3ffbfe7ffefa2ffaff3ffbfa2ffaffbffb",
  "ffaffafb3ffbfa2ffeaf2afa2b2efaa32effabebfaffffffafbafeababfaaf3aff2f6ffa233bfff7fefe33",
  "3ffa3f7bfb232afa632afa2feafef32afbffffffbfbffbaaaafaaaaaffaaebfaffffffafbefeaaaffeafbb",
  "feeeeffeaafbfbeefefeffffffafaafaaaaafaeaaafabbbbfffbbffbeeeefe3f23faababfa2222ffffffff",
  "f777ffafbafee263faff76fe3e6ffaffffff6676ff66fffeff22ff2222fa6222faf2a3faf222fa2322fe6f",
  "6efe2e2afb2aaaff2a6ffa7f7fffafbafeafabfabf3bfb2f6ffa2a2bfaff7efe2a3ffa6f6efe2a3afaeeab",
  "fa2aaafafa2aff2f2ffe3f73fb2622fa3f62ff2663fa7ff7ffffffffa627faaffafa6e6ffa2e23faffffff",
  "2faffeff77ff2622fa6623fa66a2fff72afafeaaff6fe6ff22befa22f6ff22e7fa77f7ffafbefea2a7faff",
  "f7ff2eeffa22a7fa66f6ff22effaffffff26affa62a6fa2faefaf2f7fabaa6ff"]

/-- Packed bitset 3 in the quad geo2r06neg x certificate. -/
noncomputable def certificateQuadGeo2R06NegXMask3 : Nat := sunMask% [
  "2f22fb2222ff666fff6667ff7777ffeffeg10/32fbaeeffb2223fbffffff222ffb2f22fbffffff6223fb22",
  "affbfaaafb2222ff3f23fa2222fa2623ff2263faffffffffbbffa363faff32feff7fff2223fa6676fe373f",
  "ff2f22fa2f22fa6222fa2fa2faf766feaaaafe2ff2fa2222fa22f2ff22f7fa777fffafbbfea623faaf32fa",
  "aeeffa2223faf676fe333ffb2ff2fa223fff7337fb22effaf377fb2222fe2f62fa2222fa2222fff363fa77",
  "77ffffbafea223faaf32fa2e6ffb6667fe6676ff622ffa3ff7fb6667fe6222ff33b3fbf222fa6666fe7f7e",
  "fe2efbfa2e7aff2e7bfa7fffffbffbffffffffaf3bfaffffff7f7fff6e7efeaebffa2f3afa6f7efe6e3afe",
  "6ffefeff3afaffffffbfaffbbabafbbaafffbaebfbffffffbfbbffbaabfbbfbafbbeefffbaaffbffffffba",
  "afffbffffbbaaafffeeeffbaaafbfaeafbbbbbffafafffb3bfffa2afffa2fffff7ffffafffffb3bfffafff",
  "ffeeefffa6afffe6ffffa2afffbfbfffa3efffe2afffa2fffff2afffa2afff2f6ffaffffff226fff266ffa",
  "7f7fffaffffeaf6ffaff7fff2e6ffaf26ffa777fff227ffe3ffffb22fffa62fffa22effaf26ffa226fffef",
  "eefeeeeefeeaaaffeaebfaffffffefbaffeafbfbefbffaeeeffaffffffeefefeg12/eaaafaeaaafeeafafa",
  "faaafaebaafe2f22fa2226faf333ffaaebfa7777ffafbafea2f3feafbafa2e7ffaffffff667ffeffffff3f",
  "22fa2222fe6326fa22a2faf322fb2f22ffefaffa772ffa6f2fff66fffa777fffefbffee66fffffffff6e6f",
  "fa662ffe66ffff6f2ffaffeffa662ffa662ffafffffff62ffa662fff6f66fe2266fa2662ff2263fe7777ff",
  "bffbffb373fbef76feffffff2263fa6676fe226ffb6f62fa2262faebfefa22e2faf262fa2262fe2f22fag1",
  "2/3363fa7777ffaffafea323fabf33fb2f6ffa2327fa6776fe232fffffffff2322fb6732fa23a2faf3f2fa",
  "2322fe2f22fa2222fa2322fff26ffa7777ffafbafff223faafbafa3f7ffb6223faffffff222ffa6f22faff",
  "fffff222fa22a2faf632fa2222feff32fb2222fbf222ff2f63ff7777ffbfbaffaaabfbff32fb2e6ffb2223",
  "fb6676ff222ffbbfaafb2222fbfaaafbf2a2fbf222ff6233ffaff2ffaaffffa2f6ffa2f3fff7f7ffffffff",
  "a2f3ffaff2ffffffffa3f3ffe6f6ffa2g10/a2f2ffe2f3ffa2f2fff2f2ffa2f2ff2f23fa2223fa6667ff22",
  "63fa7f77ffafbffeffffffaf37faaeefff22f3fa7777ffaaaffaffffff622ffa6223fa22a3faf223fa2223",
  "feff3ffafa2ffafa2ffffe6ffaff7g10/a2ffaff3ffffe6ffafb3ffbfe7ffefa2ffaff3ffbfa2ffaff3ffb",
  "ffaffafb3ffbfa2ffe2f2afa232efa232effabebfaffffffafbafeababfaaf3aff2f6ffa233bfff77efe33",
  "3ffa3f7bfb232afa632afa2feafef32afbffffffbfbffbaaaafaaaaaffaaebfaffffffafbefeaaaffeafbb",
  "feeeeffeaafbfbeefefeffffffafaafaaaaafaeaaafabbbbfffbbffbeeeefe3f23faababfa2222ffffffff",
  "7777ffafbafea263faff76fe3e6ffaffffff6676ff66fffeff22ff2222fa6222faf2a3faf222fa2322fe6f",
  "6efe2e2afb2a2aff2a6ffa7f7fffafbafeaf2bfabf3bfb2f6ffa2a2bfaff7efe2a3ffa6f6efe2a3afaeeab",
  "fa2aaafafa2aff2f2ffe3f73fb2622fa3762ff2663fa77f7ffffffffa627faaffafa2e6ffa2623faffffff",
  "2f2ffeff77ff2622fa6623fa66a2fff722fafeaaff6fe6ff22b6fa22f6ff22e7fa77f7ffafbefea2a7faff",
  "f7ff2eeffa22a7fa66f6ff22effaffffff26affa62a6fa2fa6faf2f7fa32a6ff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g2592/"])
private noncomputable def m2 : Nat := certificateQuadGeo2R06NegXMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo2R06NegXMask1
private noncomputable def m3 : Nat := (sunMask% ["g2592/"])
private noncomputable def m4 : Nat := (sunMask% ["g2592/"])
private noncomputable def m5 : Nat := (sunMask% ["g2592/"])
private noncomputable def m6 : Nat := (sunMask% ["g2592/"])
private noncomputable def m7 : Nat := certificateQuadGeo2R06NegXMask2
private noncomputable def m7c0 : Nat := certificateQuadGeo2R06NegXMask3
private noncomputable def m8 : Nat := (sunMask% ["g2592/"])
private noncomputable def m9 : Nat := (sunMask% ["g2592/"])
private noncomputable def m10 : Nat := (sunMask% ["g2592/"])
private noncomputable def m11 : Nat := (sunMask% ["g2592/"])
private noncomputable def m12 : Nat := (sunMask% ["g2592/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [6797]
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-2, 1, 1) (0, 1, 1) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 18 24 m1 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [6, 16811, 59124, 72373, 23993, 24030, 31769, 16915, 17018, 31437, 63923, 167158, 25067, 158,
    29389, 22401, 59452, 22719, 44424, 59459, 68790, 97893, 50492, 24079, 169967, 40871, 78187,
    50776, 7492, 247340, 68999, 119666, 44643, 39998, 7579, 531, 112947, 91559, 63902, 155326,
    124949, 44585, 168430, 119806, 119845, 198269, 8202, 28729, 18115, 28700, 28715, 2681, 59795,
    136059, 206402, 235463, 24240, 89697, 162279, 17906, 64317, 28623, 175270, 1289, 51443,
    164149, 44676, 184679, 136262, 22947, 18923, 167243, 24306, 68841, 884, 7481, 64299, 51026,
    17653, 193443, 164270, 60331, 68814, 64127, 120839, 65928, 38616, 1025, 30975, 60008, 18054,
    44931, 167258, 81436, 78633, 45227, 44969, 189735, 77018, 120368, 210735, 79921, 80863, 7199,
    1059, 65391, 34597, 183775, 118459, 149941, 43593, 141850, 135972, 119952, 155464, 51983,
    117795, 77167, 114267, 136804, 147570, 61379, 108534, 193471, 203699, 184893, 170278, 64415,
    2206, 188321, 2995, 138031, 9198, 92160, 9206, 98003, 197798, 28539, 79795, 120430, 164461,
    91714, 164398, 200150, 180784, 119991, 71091, 115274, 29965, 2815, 9141, 61430, 34734, 164437,
    118322, 176829, 138032, 46486, 60966, 8553, 193672, 39004, 121020, 46580, 127849, 142112,
    34677, 117644, 45964, 61087, 247484, 61099, 46160, 241518, 228031, 47082, 20229, 30086,
    211225, 127171, 69665, 53213, 175972, 134815, 10541, 71231, 32703, 127940, 88259, 121669,
    79483, 251781, 26961, 59646, 118418, 51657, 9689, 78420, 47272, 51998, 9132, 51535, 122263,
    222636, 193657, 174299, 175929, 121268, 32109, 167935, 45826, 73215, 188569, 79989, 80912,
    99561, 66837, 32268, 69501, 198231, 138582, 115688, 46831, 233057, 73838, 235551, 54439,
    96746, 90964, 44027, 96753, 46266, 23114, 28977, 203470, 92494, 26817, 54499, 172991, 52313,
    195174, 35852, 2539, 9539, 53131, 163789, 198753, 71642, 60584, 121062, 60596, 12031, 60641,
    70476, 108063, 74081, 10568, 12078, 88276, 151550, 163122, 73724, 54575, 138524, 84542, 52017,
    219143, 138054, 19959, 9903, 176722, 194737, 77295, 74215, 106773, 29870, 73983, 35543, 96840,
    99650, 61779, 167398, 109412, 125357, 234532, 85018, 96355, 39946, 173113, 190321, 39122,
    43838, 53077, 127695, 54106, 60608, 35592, 23565, 54204, 158601, 152127, 47193, 65298, 194272,
    155912, 246378, 206346, 130351, 234886, 256764, 134926, 115918, 221461, 232137, 62181, 254714,
    183822, 20531, 252542, 12326, 240885, 189556, 128001, 242040, 125894, 192710, 190485, 55082,
    55102, 125980, 167418, 214921, 55165, 163454, 228273, 258887, 228885, 207626, 71865, 224128,
    27120, 165335, 4640, 163011, 20584, 171134, 160605, 232369, 142793, 39429, 229316, 233264,
    85895, 142856, 163829, 142931, 13102, 130877, 254799, 240445, 258897, 248825, 192794, 194927,
    199214, 36502, 190758, 126140, 203890, 183888, 148329, 62451, 127037, 88740, 130957, 91181,
    209156, 90438, 259694, 227620, 74919, 160237, 195910, 246547, 190865, 103759, 20881, 229547,
    176517, 143269, 99092, 20926, 13754, 181401, 141493, 139120, 222501, 174761, 147432, 217801,
    114739, 143340, 259037, 264212, 56046, 36882, 261597, 36906, 160912, 186146, 56139, 169453,
    262076, 221167, 110801, 227737, 181589, 212444, 79359, 263997, 239229, 223939, 204766, 249936,
    162531, 126270, 206636, 207151, 78533, 161259, 139381, 161266, 5560, 246013, 23729, 253165,
    240635, 256935, 75430, 197916, 131805, 117067, 254388, 21518, 80317, 144198, 62799, 225471,
    101369, 104293]
private theorem eq2c0 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-2, -1, -1) (0, 1, 1)
  c2c0 = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [148477, 146060, 62878, 146615, 217906, 246665, 180185, 209739, 253489, 258376, 209756, 259840,
    230114, 230139, 6128, 101453, 212300, 174146, 129121, 191378, 210846, 260569, 15205, 239065,
    49127, 215916, 100933, 217288, 57113, 100087, 132577, 198044, 94776, 98612, 244481, 161642,
    108643, 21604, 128714, 248932, 243960, 239797, 172067, 257393, 57433, 229601, 113771, 239665,
    216028, 108012, 259417, 57469, 221871, 196381, 76001, 137269, 139750, 100680, 124125, 216715,
    247298, 232616, 128434, 259279, 117514, 27711, 15611, 95069]
private theorem eq2c450 : m2c0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-2, -1, -1) (0, 1, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-2, -1, -1) (0, 1, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat := [6793]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-4, -1, -1) (0, 1, 1) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [6793]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-4, -3, -3) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat := [6797]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-4, -1, -3) (0, 1, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [6793]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-4, -3, -1) (0, 1, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c7c0 : List Nat :=
  [30846, 16811, 16832, 117526, 63777, 141, 38493, 31227, 44434, 65787, 29374, 6995, 16889,
    167205, 76889, 59318, 22744, 89671, 38524, 22427, 50519, 81336, 41041, 17182, 50463, 17239,
    227107, 155727, 7579, 115130, 193216, 197500, 22968, 50646, 44643, 207067, 81405, 162913,
    72390, 68347, 218959, 170038, 206402, 59665, 73017, 17869, 129414, 187766, 87656, 91411,
    96107, 44941, 96235, 209177, 151023, 8202, 98915, 8420, 170133, 84394, 137807, 86055, 193597,
    40318, 210079, 201953, 151680, 126843, 1059, 59838, 33771, 244915, 29178, 172800, 18237,
    164141, 180747, 105825, 29706, 32003, 7766, 141203, 65158, 68407, 38607, 17580, 42373, 81436,
    120764, 188654, 175847, 38616, 2683, 84594, 27981, 61283, 973, 7199, 18439, 119349, 149943,
    45794, 68116, 189735, 18923, 61317, 77142, 162964, 218670, 18470, 41211, 64343, 64203, 117795,
    162334, 193643, 71238, 198553, 210721, 180867, 2225, 80839, 217127, 174610, 138032, 136852,
    173037, 200899, 219143, 117644, 28539, 163111, 151211, 108618, 121904, 70761, 102507, 125319,
    188830, 45566, 179239, 7658, 1401, 79626, 31537, 81694, 189230, 135972, 155464, 151137,
    167872, 115341, 9656, 189908, 201320, 220861, 51516, 115272, 142356, 134286, 138054, 45954,
    125615, 102283, 105945, 39905, 79591, 208806, 68862, 99570, 214593, 53854, 147965, 100519,
    20328, 193630, 163380, 146931, 100311, 187393, 224411, 125360, 115763, 176485, 119057, 99749,
    11707, 128649, 232871, 69383, 47232, 92537, 87495, 25398, 87674, 69162, 184855, 34951, 167760,
    25677, 61005, 232892, 155416, 60518, 155136, 127603, 176669, 84872, 81567, 149255, 173053,
    45593, 92379, 87783, 26117, 74206, 176408, 119901, 154707, 23485, 90755, 20091, 212527,
    121440, 9459, 52837, 180962, 72534, 74002, 86578, 74325, 3414, 43697, 61773, 195556, 125357,
    10328, 173113, 135935, 190321, 66582, 183365, 61996, 237278, 229295, 26295, 185222, 250918,
    107824, 211000, 30218, 24792, 152119, 155874, 67077, 107406, 53440, 128828, 195589, 86807,
    118360, 77468, 46341, 9591, 164398, 77167, 26534, 25797, 188569, 53582, 10912, 19291, 178426,
    66837, 61568, 77970, 81778, 69501, 9419, 71473, 69510, 53658, 226599, 73983, 121990, 35543,
    68188, 113447, 69359, 165041, 24735, 92938, 170759, 69637, 125805, 214762, 19516, 11620,
    54242, 92508, 2612, 54575, 47661, 121688, 169113, 185437, 241244, 30241, 256632, 187999,
    221461, 170821, 257666, 241968, 54732, 82779, 242040, 193140, 136393, 213418, 229731, 207492,
    125928, 207530, 55133, 168102, 213562, 163461, 179320, 197039, 210189, 69765, 260407, 214951,
    229310, 248425, 261942, 110024, 83025, 188073, 215005, 155530, 71917, 263359, 185740, 163493,
    142931, 215085, 254972, 224206, 203029, 126057, 222727, 241025, 130877, 126089, 241049,
    126099, 194898, 152583, 165479, 181370, 210970, 190780, 148329, 167491, 67248, 74908, 13376,
    103650, 30309, 13469, 4981, 242353, 241931, 5048, 13544, 246547, 159237, 48692, 112635,
    204879, 211684, 48745, 253910, 80412, 150716, 204881, 62933, 230528, 117117, 139503, 146084,
    191301, 209739, 222241, 21534, 212300, 179630, 41701, 148690, 123697, 201231, 244702, 232597,
    237945, 226856, 21558, 75789, 209778, 119316, 259378, 249709, 256450, 182722, 68526, 243031,
    67606, 132577, 242574, 169224, 15326, 262422, 183691, 57234, 132630, 200513, 230605, 221840,
    166401, 231129, 225241, 260848, 264235, 41728, 33129, 186670, 202697, 207158, 72286, 249807,
    223264, 113771, 259417, 219974, 238073, 6573, 94965, 254087, 129160]
private theorem eq7c0 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-2, 1, -1) (0, 1, 1) c7c0
  = m7c0 := by decide +kernel
private noncomputable def c7c450 : List Nat :=
  [98644, 255434, 253942, 21687, 155630, 172158, 191698, 95069, 202788, 262482, 146233, 158250,
    16048, 58070, 214153, 39578, 39593, 234819, 168685, 58165, 166776, 133591, 191967, 112085,
    95553, 58370, 168304, 63542, 16371, 178165, 233137, 235709, 183532, 40205, 182113, 149021,
    149025, 251828, 58456, 145227, 230997, 231754, 250017, 245545, 38236, 38241, 207299, 58697,
    210752, 176195, 89417, 240344, 154499, 22062, 33503, 84070, 158872, 223857, 263369, 112295,
    89611, 127092, 264246, 175526, 38443, 173657, 187287, 246312]
private theorem eq7c450 : m7c0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-2, 1, -1) (0, 1, 1)
  c7c450 = m7 := by decide +kernel
private theorem eq7 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-2, 1, -1) (0, 1, 1) (c7c0
  ++ c7c450) = m7 := (fastChain eq7c0 eq7c450)
private noncomputable def c8 : List Nat := [6797]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-4, 3, -1) (0, 1, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat := [6797]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-4, 1, -3) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [6797]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-4, 3, -3) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [6797]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-4, 1, -1) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [6793]
private theorem eq12 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-2, -1, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 24 m12 maskTab R06.flagTab = true := by decide +kernel

private theorem done1 : Certified 17 23 dirs17 dirs23 (3,0,1) (-2,1,1) (0,1,1) R06.union m0 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq1
    sp1
private theorem done3 : Certified 17 23 dirs17 dirs23 (3,0,1) (-4,-1,-1) (0,1,1) R06.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (3,0,1) (-4,-3,-3) (0,1,1) R06.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (3,0,1) (-4,-1,-3) (0,1,1) R06.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (3,0,1) (-4,-3,-1) (0,1,1) R06.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (3,0,1) (-2,-1,-1) (0,1,1) R06.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (3,0,1) (-4,3,-1) (0,1,1) R06.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (3,0,1) (-4,1,-3) (0,1,1) R06.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (3,0,1) (-4,3,-3) (0,1,1) R06.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (3,0,1) (-4,1,-1) (0,1,1) R06.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (3,0,1) (-2,1,-1) (0,1,1) R06.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done12 : Certified 17 23 dirs17 dirs23 (3,0,1) (-2,-1,1) (0,1,1) R06.union m0 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq12
    sp12
private theorem done0 : Certified 17 23 dirs17 dirs23 (3,0,1) (-1,0,0) (0,1,1) R06.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done7
    done12

theorem complete : Certified 17 23 dirs17 dirs23 (3,0,1) (-1,0,0) (0,1,1) R06.union 0 :=
  done0

end Sun273568.Quad.Geo2.R06.NegX
