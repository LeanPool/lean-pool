/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R06Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R06Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R06.NegX
/-- Packed bitset 0 in the quad geo8r06neg x certificate. -/
noncomputable def certificateQuadGeo8R06NegXMask0 : Nat := sunMask% [
  "ffaff8a9acf8abaefbf9abf8f9aaf889a8f8ffffff99a8f889a8fcefeeff8bf8ffbbeefe89a8ffabfafa89",
  "a9f9f9aff88dacf889e8f899f9f9ababfaaffafafdeefc89eff98bfffaffbff9f9acf8faaafaf8aef8f8aa",
  "fafaeafffcedfef8a8f8fffffffaeafafaf8fff8e8f9f8e8fffbaafaf8a8f9f9affff8b8f8f8ecf8f8a9f8",
  "fcf8f9feeafafffffff8eff9fafffaafaff9aaaeffabaafbfcaafda8aaf9bfb9f9a8a9fbbaaafbacbcf9e8",
  "acf9aafaffaaecf9afaafbabeaffa8a8f9b9aff9b9bdfbb9e8f9a8a8f9a8f8fdaffaffb8bafdbdbff9ffff",
  "ffefeffeccecfceeeefeceeffcfdfffdeeeefeffffffdcecfccfecfcccecfccefcffccecfeccecfeefeefe",
  "ccecffddeffccfecfcfdecfcfdfdfdccecfdeeeffefffffffdfffdeffffeafaff9f8aff9bafafbe8aaf9b9",
  "aaf9eeeeffa8a9fbb8b8f9b9b9f9e8b8f9aafcfff9f9f9aaaafbabaafbafb8f9b9affbaaaafbaaeafba8aa",
  "ffa8e8f9aeebfbb8aaffa8affffafffbffffffccfcfceefeffccfefcfdfffdccfcffdcfdfedcfcfcffffff",
  "ccfcfcfefeffccfcfcfcfcfceffefeccfdffddfffcecfefedffdfdecfcfcffffffeefefefcfefcccfffdce",
  "g10/88ecf8baeafac8faf8a8eaf8fcecfc88e9faf8e8f8ffffffc8f8f98af8ff98e8f8ffeefeebeafa88ec",
  "fd99eff888e8f888e8f8c8e8f888effcbefbfaffffffafeffb8afffaffaffa88acfaabbafaf8affaa8aafa",
  "88a8fa88f9fa98affa8fa8faffffff8af9ff88f8facfa8faabaafef8a9fb99affeaaaafa88e8faffffff88",
  "acffaeeafafdeeff88effb8efffaffeff8cfecfcafeefacfeff8afeff8fffcf8ffedfa9ffdf98ffcf8cffc",
  "f8ffffffcfecfc8fecf8bffffbffffff9feff88ffcf98ffcf89ffff98fecfeffffffbfeffc8feffb8ffffa",
  "efefffccecffeeeefffceefdfceffddffffdeeefffdcecfdcceffdffffffcefcffdcfefdccecfdefeeffcc",
  "effdfdeffdccfcfdccecfdddecfdccecfdfeeffffceefdfceffdeeg148/efeff889ecf8abfaffcbeaf8a9e",
  "afaffffff89e9fa9ff9f989f9fac9eff88bfaff99ecf88be8f8abeafacfecfdbbeffac9e8faffffff89e8f",
  "8ffffffafeafabfeafc8ffff98bffffefeffca9aef8eabafac8aaf8aaeaf888aaff88affab8faf899aaf8c",
  "8aaf88afaffcfeffccceefcffffff88eaf9fbaffa88aaf89bfbf988abf8ffaaf9aeeafab8aefc88afff8bf",
  "ffaefbfff8aacffaaaaffeeaaffbaaaff8aa8ffaaa9ffbbbbfffaaffffaafff8ff9ffceecffaae8ffabaaf",
  "f9aa8fffbafff8ea8ff8af8ffffffffaea8ffeeefffbbbbffceefffcaffffefaffc88adf9ffffffcaaff8f",
  "8abfa98aff8d9b9fb98a9f88aa9f8d9b9f98af9fffffffff8adf8abfbfacceffdfdeffdc8a9f888f9f8c8b",
  "9f8a8adf8ffffffbcaffc88bff98afffaaffff888fcfceefefec8fef8aafefe8afcffcffdfe98fff988fcf",
  "8cffcf88afcffccfcfcffffffabfffa88fdfbbbfffa8cfcf8c8fcf888fcf88ffcf8ffffffbffefccffffdf",
  "fffffafffff8ffdf9affffbcffbf9affbf98ff9f98ff9fb9ff9f9fffffffff9f98ff9ff8ff9f98ff9f9fff",
  "fff8ff9fd9ffff9cffbf9cffdfdaffbfffff9ffffffffbffbfd8ffff98fffffffeffd8fadf9bbbfffc9aaf",
  "9fceefd88a8f988edfbb8f8f988a8f9eaaafb8af8ff8ae8f9b8a8fdfbaaff8aa8fd99aff9aaabfb88e8f98",
  "8f8f9c8a8f9bffbfbb8aafdffffff8ffffbaffff8aaaefaaaaafbcaabf8affaf888b8f8c8b9fafdecfce8a",
  "8f8c8a8f88afaff8ce8f899b9f9abfafaffa8fb99aff888a8f889e8f8aaaafa88a8f8aeeafab8bafffffff",
  "ffafffaefeffccfecfdefeffecfeefeefeefccfecfccffdffffeefccfecfccfecfcdffcffefecfccfecfdf",
  "fffffcfedfddfeffccfecfccfecfccfecfcg18/cfefffeffffeefaffaeaaffaeaaafaeaeafaebfafefaaaf",
  "afffffffaaaffeaaafffbbffbeafaffffffffeaaafaebabfafaaafbffaffaeaaafafbfbfbeaaaffeafafae",
  "eeafafaaafeeaaffbeafffaffaff8f8adf8fffffff9bbf9f9bbf9f8abfffaa9faf8a9f8ffa9fcf8b9f8faf",
  "dfffceffcffb9f9fbabfaf8a9f9f9aff8f8b9f9f9f9f9f8a9f8fffffffeebfefcabfcfffffffefffeafaff",
  "99bbdf9aaaafbg12/9bb9f988a9fbd8a8f998acf9ffffff9bf9ff8fe8f9cceffdabeafb88a8fb9daff9a8a",
  "8f9aaeafb88aaff88f8f9affaffb8aaffa8aff9fffffbafaff8a9afffabaafaf9bbf9a9aaf8adacf8a9a9f",
  "abbaafaa9e8f8fda8f8ebfbffe9e8faabaafabbaafaa9e8f9b9affaa9a9f8a9e8f8aba8ffa9acf8ffffffb",
  "9affda9affbabfffaafbff8eaaefabaaafac8aaf8acfaf8aaaafacfedfff8afffc8a8f9e8e8f88af8ff88e",
  "8fa88acf8ffffffcfa8f9f9aff888a8f8b9f9f9ccecfca8a8f8feeffaffffff9fbff98ffffaafaffa99bdf",
  "9aafaffc8faf8a8fbf8ffffff88a9fab8a8f8ffffffc8aff8dbffff8fecf888a8f8abaafa88b9f9ddfffcf",
  "aa8f888e8f8c8a8f888aaf8afeafab8bafc88affd8effffafaff8aabefaaaeafac8faf8a8eafaf9bef8b9b",
  "bfb9faaf888aff8c8aafc8afaff8feaf989eaf8ababfa99bbf999aff888bffaf8eafc88aaf8aaaafaaeeaf",
  "ab9bbfd88affbeefffefffffccdfffceffffeedfefcedfefccdfcfccdfdfefdfcfcfdfcfcfdfffccffcffc",
  "dfcfcffffffeffefeffffffddfffccffcfccffcfccdfcfcfdfffceffefefdfefcddfffdcffffebfbfffbfa",
  "ffabfbbfbdfbff9bfaaf99fa8f89fa9faffffff9faff9dfb8f89ffaff9fe8f89faff8bfaafa9fa8f9ffaff",
  "a9fa8fcbffafe9fa9f8dfecfcbfeafafffbfd9faff9ffffffafaff888acf8aaaafad9bbf9a8aaf8faaafaf",
  "ffffffab8f888a8f8c9a8f89bf9ffa8e8f888a8f8abaafa88a8fb9baff8a8aafcb8eff9aabafaaaaafaaef",
  "bfaf8aefc98aff9cafffa"]

/-- Packed bitset 1 in the quad geo8r06neg x certificate. -/
noncomputable def certificateQuadGeo8R06NegXMask1 : Nat := sunMask% [
  "ffaff889acf8abaafaf9aaf8f9aaf889a8f8ffffff99a8f889a8f8efeefe8bf8ffabeafa89a8ffabfafa89",
  "a8f9f9aff889a8f889e8f899f9f9abaafaaffafafdeefc89aff98bfffaffbff9f8acf8faaafaf8aaf8f8aa",
  "f8faaafffcedfef8a8f8fffffffaaafafaf8fff8e8f8f8a8fffbaafaf8a8f9f9affff8a8f8f8e8f8f8a8f8",
  "f8f8f8feeafafffffff8aff9fafffaafaff9aaaeffaaaafbe8aaf9a8aaf9bfb9f9a8a9fbbaaafba8a8f9e8",
  "a8f9aafaffa8e8f9afaafbabaaffa8a8f9b9aff9b9b9f9a8e8f9a8a8f9a8f8f9aefafbb8aafdb9bff9ffff",
  "ffefeffcccecfceeeefecceffcfdfffdeeeefeffffffdcecfccfecfcccecfccefcffccecfcccecfcefeefe",
  "ccecffddeffccfecfcfcecfcddfdfdccecfceeeefeffffffddfffdcefffeafaff9f8aff9aafafbe8aaf9a8",
  "aaf9eeeeffa8a9fbb8a8f9b9b9f9e8a8f9aaf8ffb9f9f9aaaafbabaafbafa8f9b9aff9aaaafbaaeafba8a8",
  "ffa8a8f9aeeafbb8aaffa8affffafffbffffffccfcfceefefeccfefcfdfffdccfcffccfdfedcfcfcffffff",
  "ccfcfcfefcffccfcfcfcfcfceffefeccfcffddfffcccfcfcddfdfdccfcfcffffffeefefefcfefcccfffdce",
  "fffeffffff88ecf8aaeafac8eaf8a8eaf8fcecfc88e9faf8e8f8ffffffc8e8f88af8ff88e8f8eeeefeabea",
  "fa88e8f999eff888e8f888e8f888e8f888eff8aeeafaffffffafeffb8afffaffaffa88acfaaaaafaf8aafa",
  "a8aafa88a8fa88f9fa98affa8fa8faffffff8af8ff88f8fa8fa8faabaafaf8a8fb99affaaaaafa88e8faff",
  "ffff88a8ffaeeafafceeff88affb8afffaffeff8cfecfcafeefacfeef8afeff8ffecf8ffedfa9ffdf98fec",
  "f8cffcf8ffffffcfecfc8fecf8bffffbffffff9feff88ffcf88fecf89ffff98fecf8ffffffbfeefc8feff9",
  "8ffffaefefffccecfdeeeefffceefdeceffdddfdfdeeefffdcecfdcceffdffffffcefcffccfcfdccecfdef",
  "eeffcceffdddeffdccecfdccecfdccecfdccecfdeeeffffceefdfceffdceg148/afeff889ecf8abeaffc9e",
  "af8a9eaf8ffffff89e9fa9ff8f889f8f8c9eff88bf8ff89e8f889e8f8abeafacdecfdbbeffa89e8f8fffff",
  "f89e8f8ffffffafeafabfeafc8ffff98bffffefeffc88aef8aaaafac8aaf8a8aaf888aaff88abfa98faf88",
  "8aaf8c8aaf88afaffcfeffccceefcffffff88aaf9bbaffa88aaf899fbf988aaf8ffaaf8aeeafab8aafc88a",
  "fff8afffaafafff8aacffaaaaffeaaaffaaaaff8aa8ff8aa9ffbbbbfffaaffffaafff8ff8ffceecff8aa8f",
  "fabaaff8aa8fffbafff8aa8ff8af8ffffffff8aa8ffeeeeffbbbbffceefff8affffafaff888adf8ffffffc",
  "8abf8f8abf888aff899b9fb98a9f888a9f8d9b9f98af9fffffffff8a9f8abfbfacceffdddeffc88a9f888e",
  "9f888a9f888a9f8ffffffb8abfc88aff98afffaaffff888fcf8eefefec8fef8aafefa88fcffcffdfe98fff",
  "888fcf8cffcf88afcffccfcfcffffffabfefa88fcf9bbfffa88fcf888fcf888fcf88ffcf8ffffffbffefcc",
  "ffffdffffffafffff8ffdf9affffbcffbf9affbf98ff9f98ff9fb9ff9f9fffffffff9f98ff9ff8ff9f98ff",
  "9f9ffffff8ff9f99ffff98ff9f9cffdfdaffbfffff9ffffffffbffbfd8ffff98fffffefeffd8facf9bbbff",
  "fc8aaf9eceefd88a8f988a9fb98f8f988a8f9eaaafb8af8ff88e8f988a8f9fbaafb88a8f999aff9aaaafb8",
  "8e8f988f8f988a8f9bffbfbb8aafdffffff8ffffbaffff8aaaefaaaaafac8aaf8affaf888a8f888a9fadce",
  "cfc88a8f8c8a8f88af8ff88e8f899b9f9abfafaffa8f999aff888a8f888e8f8aaaafa88a8f8aeeafab8aaf",
  "ffffffffafffaefeffccfecfcefeffecfeefcefeefccfecfccffdfedfecfccfecfccfecfccffcffcfecfcc",
  "fecfcffffffcfecfddfeffccfecfccfecfccfecfcg18/cfeffdeffffeefaffaeaaffaeaaafaeaaafaeafaf",
  "aeaaafafffffffaaaffeaaafffbbbfbeafaffffffffeaaafaebaafaeaaafbfbaffaeaaafafbfbfbeaaafae",
  "afafaeeeafafaaafeeaaffbeafffaffaff8f8adf8fffffff9bbf9f9bbf9f8a9fff8a9faf8a9f8ffa9f8f8a",
  "9f8faf9fffcedfcffb9f9fbabfaf8a9f9f9aff8f8a9f8f9f9f9f8a9f8fffffffeebfaf8abfcfffffffefff",
  "eafaff999bdf9aaaafbg12/99b9f988a9fb98a8f988a8f9ffffff9bf9ff8fe8f9cceffdabaafb88a8f999a",
  "ff988a8f9aaeafb88a8ff88f8f9aeeafbb8aaff88aff9fffffbafaff8a9afffabaafaf9bbf9a9aaf8a9a8f",
  "8a9a9fabbaafaa9a8f8e9a8f8abf8ffa9e8f8abaafaabaafaa9a8f9b9aff8a9a8f8a9e8f8a9a8ffa9a8f8f",
  "fffffb9affca9aff9abfffaafaff8aaaefaaaaafac8aaf8a8faf8aaaafacfedfef8afff88a8f8c8a8f88af",
  "8ff88e8f888a8f8ffffff8fa8f9f9aff888a8f899f9f9ccecfc88a8f8feeffaffffff8faff98ffffaafaff",
  "899bdf9aafaffc8faf8a8faf8ffffff88a9fa98a8f8ffffffc8aff89bffff8fe8f888a8f8abaafa88a8f9d",
  "dfffcf8a8f888e8f888a8f888a8f8aeeafab8aafc88aff98affffafaff8aaaefaaaaafac8faf8a8aaf8f8a",
  "af899bbfb9faaf888aff8c8aaf88afaff8feaf888aaf8abaafa99bbf999aff888aff8f8eaf888aaf8aaaaf",
  "aaeeafab9bbfd88aff9cefffeeffffccdfffceffefecdfefcedfefccdfcfccdfdfeddfcfcfdfcfcfdfffcc",
  "ffcffcdfcfcffffffeffefeffffffddfffccdfcfccdfcfccdfcfcfdfffceffefefdfefccdfffdcffffebfa",
  "fffbfaefabfbbfbdfbff9bfaaf89fa8f89fa9faffffff9faff8dfa8f89ff8ff9fe8f89faff8bfaafa9fa8f",
  "9bfaffa9fa8f8bffafa9fa8f8dfecfcbfeafabffbfd9faff9ffffffafaff888acf8aaaafad9bbf9a8aaf8f",
  "aaafafffffff8a8f888a8f8c8a8f89bf9ff88e8f888a8f8abaafa88a8f999aff888a8f888eff8aaaafaaaa",
  "afaaefafab8aafc88aff98afffa"]

/-- Packed bitset 2 in the quad geo8r06neg x certificate. -/
noncomputable def certificateQuadGeo8R06NegXMask2 : Nat := sunMask% [
  "2f23fb2f22fe3f62ff2f26faffffffbfaafbafafff2f6ffbefaafa2ff2fb6ffffa2f62faafaafbffffff2f",
  "62fbaff2ff6f23faff6ffe2f2bfaafaafaaffafb2faafa2f22fa3fb7fb6222fb7223faeaaefa6666ff7f3b",
  "fbfaaaffe2afff626ffbeaaaff62f2fa6f2ffa6266fafbfbfb6232faeebbfbe2f2ff6a23faff2ffa6f2efa",
  "eaebfa6222fa6f2afa6622fafffffff223fff263fff2b3fbf66ffffe3ffbfffffff2affff2effbfeeffff2",
  "23fbf62ffbfffffff323fff223fff333fbfffffff333fbff2ffbf32ffbfaabfbff23fffa2ffbf667ffffa7",
  "fb3373fb3373ff3373fb7773fb3f7bfbbffffbbbffff3f7ffbfbfbfb3373fb7f7ffb337ffbffffff337ffb",
  "377bffb3f3ff33f3fbfbfffb3f7bfbbbfbfbf77fff3f7ffb3773fbbbfffb2222fb2222fb223ffb2322fbff",
  "ffffbeaeffa2affffaeffbebaafbffbbfb662ffb2273fb2362ffffffff2622fba2f2ff2223fbffffff232a",
  "ffaeaafb3f33fb2a2afb2f22fb22a6fb22a2fbaaaafa22f3faffffff7ffbfbbaaafbb2afff22effbeabafa",
  "f3a2fa66bffa2fe6fafffffff2a2fa22a2ffa2f6ff22a3faffaffa2faffaeaaafe22a2fa2aaafa26affa22",
  "a6ffaaeafbaaeafa2a62fb2afafa2efafabaeefbafefff2afffaeaeafaaaeafa6eeffafa62fe2b62fe6e66",
  "fe6f66ffaaf3ff2f6ffafa6ffa2b6afaaeeaffbbfbfb6e6afa2e62fe2ae6faf777ff3bbbffffffff3b33ff",
  "3f3bffbbbbffb3ffff337ffffbbbff3f33ff773fff33f7ff3333ffffffff3333ffbffbff3333ffffffff33",
  "3bffbbfbff33f3ff7f7fff3733ff37b7ff6e62fb6ee7fe2a72ff2a62fa2e7afefafaffffffff7e6ffeeafa",
  "fbfaeafa6e6ffa2a62fa2b63fa3a63feaa63fbaafaffaafbfafa6ffa3f7afaeaeafafe66fe2a6afaaeeafa",
  "2ae6fa7f33fbf333fb3373fb7f77ffffffffbbbffbfbbfff7f7ffffbbbfb33b3fb773ffb33f3fb3333fbf3",
  "33fb33b3fbb3f3ff3333fbfbbffbb33ffbbbbbfbbbbbfb7f7fff3733fbfffffff377fff36efffff6fffafe",
  "fffe7efffffffff2fffff26g10/266fff66ffff276ffff66fffffffff266fff2f6fff267fffafffff36eff",
  "faeffff266fffa6efff666fff2e6ff2262fbaaeefa2362fa2262ff2e7afafeeefff2efffffffffeffafa2e",
  "72fa666ffaa272faabeafa2262faa262fba2f2fff267faff7ffb636afaeefffe2262fa3f7bfb2e62ff22e7",
  "fb2226ff2326fa2a27fa2326fe3e3ffaffffffa2afff226ffeeaaeff2f27fa7f7ffb337ffb6766fea226fa",
  "ffffffa2f6ff2267fafb3ffaa32ffaffffff262ffa2faefa2626fa67e6fe2323ff3223fff223ff2223fffe",
  "3bg15/37fffeaafffffffffeeafff22e7fff323ff2223ff3333ffa2f3ff2233fffa2fff232bffbbbbffa2f",
  "3ffaabbff266ffff3b7ffe66eff222afaff6afa222efa2e3bfabaaafbe2afff22fffaffffff333bfbefaff",
  "a226afb232afa662afaf33ffba2faff6a2bfafb3ffb232afaabaafe22fafaaa2afb2e2aff22affaa2f2ffb",
  "2f2fabaf2faffffffeefefebbfffba3ffffb3fffbeafafaaaf2fbeffffaa6f2faaffffaaffffab3f3fbf2f",
  "6ffa2f3fafbfffebbfafaaafafaa2f2faaefafaeefefeaaf6fag150/63a2fbffffff6222fbfe3afbfaaafb",
  "e2fffff26fffeaaafbe222fbeeaffbf373fb632ffb62a6ff6623fbe2faff6223fbfb2ffbe32afbeafaffff",
  "ffff6aaafbf666ff62a6fb6e66ff2222fa2a22fa3333fbffffffbfaffbf2affff66ffeffffff2223fa6f2f",
  "faf362fa2b22fb2362fa22a2fba2f2ffababfafa2ffe232afaaeaafaaaaafa3a2aff2ffffaf3f7fb2222fb",
  "af22fa222afa2322fa2e3afefaaafbb2ffff227ffaeaaafa2222fa773fff2266fe232ffafffffff223fbe7",
  "ffff6667fefaaffa232affaafaffffffff2a2eff2e22fa22a6faaaeafb2a62fa2262ff22fafa2efafafafa",
  "ffffefff2a6ffaeaeafb337ffb766ffa22e2faffffff2663faf262fbe6f6ffe667fefa6ffaffffffaaeafa",
  "e666feffffff2762fa22e6fa6a22fb6a26fa6a23faeaf2fa6e7ffaffffffeaafff6aeffaeeaafaeaaafa6e",
  "affa6a62fb7f22fa6a22fb6ba2fbebfeff6afffafa2ffa6f6efeeaaafa7a23fa6a2afaeeaafa6aa6faefee",
  "ffabaafaabaaffabfafaafbafabbaafbabafffabeffaebaefaabaafaffaffaafeafaefeffeabfafaffffff",
  "abfaffabaffafbaffaabaafbabaafaafaafaebbaffaffafaffffff6f66ff2f66feffffff2f26fa3f3efabf",
  "befbbfbfffffffffefaefaff66fe6f2ffa2f66fa2f26feff36fa3f3ffbaff7ff2f27faff2ffa6f6efeffff",
  "ff2ffefa6f6efe2f26faafa6fa6222fb2222fa2222faaaaafa2efafebaaafbafafffffffffeaaaff6666fe",
  "662ffaffe2fa2322fa2b22fa3222fba2faffaaabfafa2fffa32efaaaeafa2222fefa2aff7f33fb23a6fef3",
  "33fbf333fbfffffff333fbg13/bbffff3fffbfffffff373fbf73ffbf377fbf333fbf333fbfb33fbf7f3fff",
  "373fbfb3ffbf3bbfbfbbffbf333fbfb3bfbff3bfbf3f7ff2e6ffb2a3afaaaaafaaaaafe2f3bfabaaeffa3a",
  "fff266ffaeaaafa2222fae62ffa22e2fa6322fa2222fa2a22fbe6f6ff2223fafa2ffa676efeaaaafaafaaf",
  "a2a2afaaf22fefffffff333fff333ff7f3fff7333ff7f3bfffbbbfff3bfff777ffffbbbffffffff773ffff",
  "fffff7f3fff7f33ff7333fff3f3ff733fffff3fff7b3bfffbbfff7333ff7b3bff7f33ff73b7fffebafff63",
  "2faf733fbf626faff7efffeaafbfffffff66ffafeaafaf62ffaffaffaf662faf722fef66ffaf622fbf6faf",
  "ffeaffafefffef76ffefeeefef622fafe6afafffffff6a6fa2f3afb22affeaaaafa222afa6e7efebaaafbb",
  "bbfff22effaeaaefa622afb662ffa666efe233afa222ffaf26afba2faffaaabfefa2ffa232affaaaafb6f2",
  "bfe2aaafbf62afa6eeefe"]

/-- Packed bitset 3 in the quad geo8r06neg x certificate. -/
noncomputable def certificateQuadGeo8R06NegXMask3 : Nat := sunMask% [
  "2f22fb2f22fa2f22ff2f22faffffffbfaafbafafff2f6ffaefaafa2ff2fa6ffffa2f62faafaafaffffff2f",
  "22fbaff2ff2f23faff6ffe2f2afaafaafaaffafa2f2afa2f22fa3fb7fb6222fb6222faeaaafa6666ff7f3b",
  "fbfaaaffe2afff626ffaeaaaff62f2fa6f2ffa6262fafbbbfb6222faeaaafbe2f2ff6223faff2ffa6f2afa",
  "eaaafa6222fa6f2afa6622fafffffff223fbf223fff223fbf66ffffe3bfbfffffff2affff26ffbfeeffff2",
  "23fbf62ffbfffffff323fff223fbf333fbfffffff333fbff2ffbf32bfbfaabfbff23fbfa2ffbf667ffffa7",
  "fb3373fb3373fb3373fb3373fb3f7bfbbbfffbb3ffff3f7ffbfbfbfb3373fb777ffb337ffbffffff337ffb",
  "3373ffb3f3ff3373fbfbfffb3f7bfbbbfbfb7777ff3b7ffb3773fbbbfffb2222fb2222fb222ffb2222fbff",
  "ffffbaaafba2affffaeffbeaaafbbbbbfb662ffb2262fb2322fbffffff2222fba2f2ff2223fbffffff232a",
  "ffaaaafb3f33fb2a2afb2f22fb22a6fb22a2fbaaaafa22f2faffffff3ffbfbbaaafba2afff22effaeaaafa",
  "f2a2fa66affa2fe2fafffffff2a2fa22a2ffa2f2ff22a3faffaffa2faafaaaaafa22a2fa2aaafa26affa22",
  "a6ffaaeafbaaeafa2a62fa2af2fa2efafabaeafbafefff2afffaeaeafaaaeafa6e6ffafa62fa2b62fa6e66",
  "fe6e66ffaaf2ff2f6ffafa6ffa2b6afaaaeaffbbfbfb2a6afa2e62fa2ae6fa7777ff3333ffffffff3333ff",
  "3f3bffbbbbffb3bfff337ffffbbbff3f33ff773fff33f3ff3333ffffffff3333ffbff3ff3333ffffffff33",
  "3bffbbbbff33f3ff7f7fff3733ff33b7ff2a62fb6e66fe2a62ff2a62fa2e7afabaeaffffffff6e6ffeeafa",
  "fafaeafa6e6ffa2a62fa2b62fa2a62fa2a62fbaafaffaafbfafa6ffa2b6afaaaeafafe66fe2a6afaaeeafa",
  "2ae6fa3f33fbf333fb3333fb7777ffffffffbbbbfbb3bfff777ffffbbbfb3333fb773ffb33f3fb3333fbf3",
  "33fb3333fbb3f3ff3333fbfb3ffb333ffbbbbbfbbbbbfb7f7fff3733fbfffffff377fff266fffff6fffaee",
  "fffe7efffffffff2fffff26g10/266fff66ffff266ffff66fffffffff266fff2f6fff267fffafffff36eff",
  "faeffff266fffa6efff666fff2e6ff2262fbaaeafa2262fa2262ff2e7afafeeefff2efffffffffefeafa22",
  "62fa666ffa2262faabeafa2262fa2262fba2f2fff263fafb7ffb236afaeefffe2262fa3b7bfb2662ff22e6",
  "fa2226fb2226fa2226fa2226fa2e3efaffffffa2afff226ffaeaaeff2f26fa773ffb337ffb6766fe2226fa",
  "ffffffa2f6ff2227fafa2ffa232efaffffff222ffa2f2efa2626fa66e6fe2223ff2223fff223ff2223fffe",
  "3bg15/37fffeaabffffffffeeafff2263fff323ff2223ff3333ffa2f3ff2223fffa2fff232bffbbbbff22f",
  "3ffaaabff262ffff3b7ff666eff222afaff2afa222afa2e3afabaaafba2afff22fffaffffff333bfbeeaff",
  "a226afa232afa222afaf33ffba2faff222bfafb3ffb232afaaaaafa22fafa2a2afa262aff22aefaa2f2ffa",
  "2f2faa2f2faffffffeefefebbfbfba2ffffb3fffbeafafaa2f2faeffffaa2f2faaffffaaffffab3f3fbf2f",
  "2ffa2f3fafafffaabfafaaafafaa2f2faaafafaeefefea2f6fag150/6222fbffffff6222fbfe3afbfaaafb",
  "e2fffff26fffeaaafb6222fbeeaffb7373fb632ffb6222ff6222fbe2f2ff6223fbfa2ffb632afbeafafbff",
  "ffff6a2afbf622ff62a6fb6666ff2222fa2222fa3333fbffffffbfaffbf2affff26ffaffffff2222fa6f2f",
  "faf262fa2322fa2222fa2222fba2f2ffaaabfafa2ffa232afaaaaafaaaaafa2a2aff2ffffaf3b7fb2222fb",
  "2f22fa2222fa2222fa2e3afabaaafba2ffff226ffaeaaafa2222fa773fff2262fa232ffafffffff222fbe6",
  "ffff6667fefa2ffa232affaafaffffffff2a2aff2622fa22a6faaaeafb2262fa2262ff22f2fa2efafabaea",
  "fbffefff226ffaeaeafa337ffb666ffa2262faffffff2262faf262fbe6f6ff6667fefa6ffaffffffaaeafa",
  "6666feffffff2662fa22e6fa6a22fb6a22fa6a22fa6af2fa6e3ffaffffffeaafff6a6ffaeaaafaeaaafa6e",
  "2ffa6a62fa6b22fa6a22fa6a22fbeaf2ff6afffafa2ffa6f6efeeaaafa6a22fa6a2afaeeaafa6aa6faefee",
  "ffabaafaabaaffabaafaafbafabbaafbabafffabeffaebaafaabaafaefaffaabeafaefeefeabfafaffffff",
  "abfaffabaffafbaffaabaafaabaafaabaafaabaaffaffafaffffff6f66ff2f26faffffff2f26fa2f3efabf",
  "aefbbfbfffffffffefaefaff66fe6f2ffa2f66fa2f26faff26fa3f37fbaff6ff2f27faff2ffa6f6efeffff",
  "ff2ff6fa6f6efe2f26fa2fa6fa2222fb2222fa2222faaaaafa2efafabaaafbafafffffffffeaaaff6666fe",
  "662ffaff62fa2322fa2222fa2222fba2f2ffaaabfafa2fff232afaaaaafa2222fafa2aff3733fb22a6faf3",
  "33fbf333fbfffffff333fbg13/bbffff37ffbfffffff333fbf73ffbf373fbf333fbf333fbf333fbf3f3fff",
  "333fbfb3ffbf33bfbfbbffbf333fbfb3bfbf733fbf3b7ff222ffb2222faaaaafaaaaafa2e3afabaaaffa2a",
  "fff226ffaeaaafa2222fa662ffa2262fa2322fa2222fa2222fbe6f6ff2223fafa2ffa676efeaaaafaafaaf",
  "a2a2afa2f22faffffff7333ff7333ff7f3fff7333ff7f3bfffbbbfff3bfff737ffffbbbffffffff773ffff",
  "fffff7f3fff7f33ff7333fff3f3ff733ffffb3fff733bfffbbbff7333ff7b3bff7733ff73b7fffeaafff62",
  "2faf733fbf622fafe7efffeaafbfffffff66ffafeaafaf62ffafeaffaf662faf722faf62ffaf622fbf6f2f",
  "ffeabfafefffaf76ffefeeefef622fafe2afafffffff6a6fa2f2afb222ffaaaaafa222afa6e7efebaaafbb",
  "3bfff226ffaeaaafa222afa662ffa666efe232afa222ffaf22afba2faffaaabfafa2ffa232affaaaafa2f2",
  "afa2a2afaf62afa66eefe"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g4320/"])
private noncomputable def m2 : Nat := certificateQuadGeo8R06NegXMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo8R06NegXMask1
private noncomputable def m3 : Nat := (sunMask% ["g4320/"])
private noncomputable def m4 : Nat := (sunMask% ["g4320/"])
private noncomputable def m5 : Nat := (sunMask% ["g4320/"])
private noncomputable def m6 : Nat := (sunMask% ["g4320/"])
private noncomputable def m7 : Nat := certificateQuadGeo8R06NegXMask2
private noncomputable def m7c0 : Nat := certificateQuadGeo8R06NegXMask3
private noncomputable def m8 : Nat := (sunMask% ["g4320/"])
private noncomputable def m9 : Nat := (sunMask% ["g4320/"])
private noncomputable def m10 : Nat := (sunMask% ["g4320/"])
private noncomputable def m11 : Nat := (sunMask% ["g4320/"])
private noncomputable def m12 : Nat := (sunMask% ["g4320/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [9949]
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-2, 1, 1) (0, 1, 1) c1 =
  m1 := by decide +kernel
private theorem sp1 : fastSparse 24 30 m1 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [6, 26587, 93940, 66774, 239544, 10233, 52689, 293769, 78923, 158, 45725, 34513, 94384, 94124,
    108742, 161301, 79084, 37631, 94147, 70223, 26707, 34754, 66349, 34954, 66324, 272143, 64519,
    472, 68282, 79125, 379751, 220331, 330322, 27347, 43644, 43659, 100971, 79266, 27333, 269886,
    198494, 79411, 260789, 70100, 37792, 147121, 258487, 27714, 266443, 196035, 100925, 94841,
    198453, 317005, 10922, 42746, 44009, 310723, 293815, 129779, 195260, 94624, 289968, 412979,
    44649, 64026, 353848, 80312, 243528, 136394, 11117, 859, 104219, 933, 166796, 235464, 107149,
    236155, 286024, 108774, 160745, 198333, 282349, 268101, 11436, 311569, 115892, 52851, 161334,
    80096, 80588, 52874, 96133, 35257, 226559, 158301, 101086, 205834, 151028, 5309, 40547,
    294001, 95314, 12193, 52815, 35947, 112296, 35188, 97311, 95230, 63265, 44811, 70783, 11998,
    147417, 49929, 95637, 66977, 68478, 68494, 70907, 39133, 101536, 39403, 2291, 205680, 208839,
    11121, 49881, 70912, 1611, 187051, 1355, 46701, 189644, 330341, 198343, 189313, 45436, 111572,
    196507, 130388, 201577, 104895, 82104, 52836, 44832, 84389, 399623, 13151, 175808, 79682,
    266862, 35896, 11672, 1774, 303977, 321276, 260094, 116046, 81006, 236427, 261078, 109678,
    127053, 180531, 304164, 269996, 193528, 272707, 253739, 80734, 55599, 3837, 229401, 66409,
    97424, 250609, 243980, 39710, 304200, 45460, 322558, 113008, 252837, 169614, 71267, 400865,
    151086, 82895, 71764, 252860, 360425, 12991, 3991, 308984, 82968, 2859, 200222, 311121, 36306,
    29740, 302594, 221451, 29317, 142124, 260172, 84351, 221469, 322513, 112599, 112611, 241212,
    101708, 170157, 303671, 3869, 127713, 158974, 71573, 81852, 292291, 28806, 222602, 206321,
    108384, 39949, 52932, 14799, 81899, 286956, 46806, 206428, 250259, 50461, 200161, 68611,
    107319, 96349, 81327, 268278, 280408, 179446, 4027, 95801, 180028, 223586, 280943, 211871,
    4103, 208942, 236753, 340988, 277970, 159231, 50676, 50702, 50707, 340897, 190103, 273071,
    188501, 270214, 125966, 15443, 63381, 3238, 261416, 64223, 117046, 164643, 222680, 181704,
    310897, 83845, 181575, 118136, 211151, 29172, 294662, 190296, 132502, 200611, 144400, 171244,
    137541, 208559, 317735, 126378, 123890, 45587, 171104, 302547, 62512, 30528, 348158, 47181,
    364118, 201520, 193844, 190572, 301878, 325771, 271504, 2705, 201616, 2764, 39995, 151197,
    82259, 360503, 104948, 46447, 286673, 168432, 217835, 111385, 116836, 36437, 180885, 116888,
    130719, 193739, 317110, 143265, 153186, 67038, 68713, 180662, 170420, 151736, 72545, 14502,
    30133, 115125, 291604, 4540, 105642, 151844, 139520, 50200, 209289, 54662, 161006, 46549,
    4806, 55969, 144160, 364415, 273517, 179597, 3491, 320105, 166404, 85076, 15698, 237182,
    18046, 309051, 261736, 198767, 85143, 229969, 98207, 56106, 186601, 41211, 346276, 177459,
    17412, 30361, 273232, 65257, 205799, 179628, 256010, 111687, 273603, 233823, 218149, 96064,
    69439, 31903, 3600, 110365, 144546, 5093, 237008, 201512, 143696, 179963, 40521, 5624, 50342,
    131555, 31933, 5188, 5223, 5279, 208307, 97213, 354834, 206209, 348705, 178422, 208979, 84335,
    211754, 67112, 113055, 50477, 72216, 84414, 105378, 162083, 308992, 84485, 243835, 140672,
    340917, 31249, 152356, 4357, 337879, 125933, 31369, 268399, 325052, 84903, 236895, 110200,
    171196, 118101, 67048, 362174, 131036, 40362, 338165, 229739, 30195, 3335, 268701, 140469,
    152597, 98115, 320081, 321414, 218416, 190448, 96977]
private theorem eq2c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-2, -1, -1) (0, 1, 1)
  c2c0 = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [85793, 123780, 153416, 279406, 399640, 180007, 105787, 55384, 261799, 116571, 16152, 97152,
    158366, 233982, 5119, 241424, 56252, 163654, 5248, 240515, 247217, 273281, 97294, 368584,
    171308, 381588, 365561, 341162, 118197, 144640, 287914, 268712, 310541, 421554, 421575,
    190706, 348852, 32061, 262538, 407648, 392157, 102413, 230133, 86121, 262561, 139574, 113742,
    18498, 282833, 44399, 320487, 431014, 369420, 220881, 337664, 322947, 249015, 105998, 396057,
    288576, 218766, 425056, 63811, 274191, 372608, 395692, 295575, 390363, 305371, 113908, 322987,
    6073, 255346, 410902, 376201, 234071, 395722, 356900, 234103, 344460, 234117, 295655, 283068,
    133438, 114027, 150185, 312312, 145380, 222440, 309502, 410694, 248714, 309511, 415988,
    295693, 394485, 317966, 145430, 218874, 6403, 263023, 234188, 372685, 413137, 47264, 218899,
    418723, 182386, 431034, 202188, 141249, 349010, 202220, 424285, 331970, 290442, 416770,
    137982, 389846, 287852, 422121, 148212, 288760, 303333, 230614, 230627, 106198, 373639,
    145927, 118698, 207045, 133797, 421645, 207106, 254104, 224171, 202570, 209988, 230719, 32401,
    213877, 365765, 210008, 256573, 20312, 149642, 399733, 182695, 365874, 383829, 251517, 182738,
    404286, 62630, 87613, 146226, 274721, 365903, 177909, 358199, 148382, 172117, 396902, 421650,
    381899, 74613, 167673, 306017, 263568, 371165, 361666, 302381, 408589, 429568, 290457, 219144,
    263623, 172235, 172261, 355766, 349107, 321197, 392130, 196329, 214285, 87959, 236196, 397949,
    87990, 227268, 381956, 378320, 51317, 41689, 32729, 355049, 75450, 332471, 427123, 58249,
    409550, 67833, 7441, 21233, 51366, 306369, 21391, 360682, 306554, 224871, 248453, 173004,
    186806, 418349, 296742, 384680, 380692, 430316, 318445, 192273, 264097, 419648, 165173,
    192314, 186950, 346130, 429599, 106386, 348212, 235330, 166130, 360749, 421746, 249853,
    110856, 22324, 431043, 332761, 33287, 418204, 431059, 377657, 415852, 124261, 245717, 386816,
    332778, 264283, 421761, 33381, 324082, 377959, 51581, 75956, 275846, 22486, 431082, 89637,
    120253, 76137, 22684, 409061, 402840, 194870, 316809, 431098, 317378, 102694, 99306, 361978,
    339098, 360798, 99326, 314018, 421777, 314040, 388232, 219424, 22786, 353013, 324235, 306938,
    354099, 22870, 283888, 228753, 238086, 168780, 284033, 23347, 246040, 23439, 373040, 281809,
    400535, 173968, 414449, 289404, 356320, 197127, 419595, 339816, 241753, 366248, 246105,
    373093, 284088, 416640, 59823, 410385, 417628, 222158, 243063, 358765, 199335, 402965, 160035,
    374425, 409165, 177194, 350317, 197527, 184461, 9227, 69172, 199149, 430047, 384825, 421815,
    234471, 349572, 426236, 321106, 421828, 328870, 281889, 68065, 60154, 401563, 421842, 111056,
    381501, 246268, 396567, 396410, 297507, 51785, 384112, 406253, 342421, 179814, 382358, 342469,
    99816, 345648, 91324, 216127, 287936, 121549, 60563, 114686, 423939, 216168, 297702, 378771,
    404568, 399295, 247569, 330111, 9674, 179899, 77168, 366452, 121635, 430115, 329076, 431114,
    297773, 329123, 404621, 405447, 311964, 121775, 271231, 165570]
private theorem eq2c450 : m2c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-2, -1, -1) (0, 1,
  1) c2c450 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-2, -1, -1) (0, 1, 1)
  (c2c0 ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat := [9945]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-4, -1, -1) (0, 1, 1) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [9945]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-4, -3, -3) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat := [9949]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-4, -1, -3) (0, 1, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [9945]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-4, -3, -1) (0, 1, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c7c0 : List Nat :=
  [48110, 26587, 26608, 63134, 260268, 169437, 10115, 199453, 34789, 266341, 123049, 94214, 39076,
    79175, 129704, 64465, 26910, 34472, 34427, 247943, 48155, 68282, 199417, 64146, 368, 78991,
    27127, 34754, 27324, 108273, 242127, 10922, 163347, 142728, 150051, 157915, 175745, 45962,
    49443, 211430, 300230, 322433, 243120, 208139, 10772, 272325, 396003, 136282, 222527, 95035,
    221961, 69933, 330322, 95169, 115577, 303858, 335503, 287963, 27709, 314939, 235464, 300292,
    107149, 236155, 195812, 79554, 247826, 303900, 39420, 222300, 195260, 412979, 44649, 63617,
    114824, 266569, 269955, 189491, 79756, 28013, 340873, 37833, 79886, 35896, 1505, 11365, 70416,
    29278, 227851, 199719, 35065, 147218, 70497, 107965, 70628, 147432, 80336, 128633, 69451,
    158898, 44070, 108364, 158261, 112570, 198629, 49955, 158423, 112515, 27526, 112309, 39552,
    95527, 95461, 70957, 1521, 142189, 180326, 124615, 100980, 49903, 299115, 210947, 68534,
    61814, 104755, 160809, 54020, 95107, 158243, 48957, 208820, 95669, 28665, 70995, 308927,
    36049, 81620, 304119, 217660, 111568, 304164, 38007, 313155, 299408, 71341, 52832, 180616,
    261224, 71935, 82993, 71941, 64902, 124522, 11436, 1212, 104598, 244200, 36090, 63637, 149066,
    80659, 142844, 198300, 81062, 3837, 13543, 127727, 208892, 270795, 360425, 54147, 169671,
    237062, 255709, 197485, 294452, 82139, 13080, 44832, 361566, 273302, 201673, 164104, 338237,
    4054, 38310, 82259, 82294, 13205, 13222, 104935, 147624, 140128, 140161, 320038, 242299,
    303188, 259190, 160956, 140277, 14296, 280374, 161952, 105303, 69399, 109622, 188287, 116109,
    127034, 40616, 142222, 241212, 222734, 142931, 280408, 400376, 71817, 3989, 247103, 64857,
    206501, 82955, 322719, 40057, 288179, 101393, 201128, 255720, 268551, 54889, 160920, 223627,
    220805, 163179, 150073, 139103, 129335, 17822, 12480, 151545, 272868, 50135, 81512, 254979,
    31046, 250312, 130241, 206613, 168562, 72203, 35390, 36494, 111659, 377580, 105575, 16955,
    304510, 83585, 132038, 35729, 5566, 83648, 311190, 255829, 108443, 3335, 67551, 387368,
    235687, 304554, 320117, 319348, 117120, 399640, 17406, 132468, 196646, 31753, 256010, 190546,
    31796, 117899, 244164, 149339, 270817, 55495, 74031, 50334, 158366, 41308, 193828, 158872,
    248075, 131452, 124799, 206167, 200736, 56252, 85580, 84273, 153621, 236427, 344217, 64840,
    272579, 337982, 164051, 162069, 236404, 211556, 226603, 300633, 40153, 212474, 84400, 272909,
    168432, 343331, 40204, 124678, 16470, 73239, 163445, 273044, 127095, 261998, 15150, 137181,
    118006, 131793, 294792, 46210, 240752, 270932, 180700, 139486, 30065, 250672, 30113, 229564,
    294613, 368573, 170934, 36574, 159440, 55900, 320183, 229739, 15598, 28629, 102218, 188545,
    218119, 159509, 96991, 315104, 166404, 348688, 85793, 271635, 187517, 85166, 36763, 341033,
    187143, 281627, 322624, 171007, 126314, 126329, 312165, 105787, 85822, 83895, 346069, 144348,
    304940, 131284, 143629, 378131, 190308, 98281, 64250, 250708, 131297, 85329, 334359, 250724,
    147543, 304983, 123890, 67599, 181736, 117275, 68781, 68788, 338207, 241424, 383037, 334925,
    178402, 228115, 128965, 337391, 5175, 5248, 97243, 109735, 272201, 96572, 67458, 360501,
    36420, 36437, 84485, 243835, 300100, 151646, 29921, 322614, 82530, 190065, 193731, 278120,
    312747, 31249, 273071, 164553, 65223, 161576, 74540, 273112, 360513, 115119, 162279, 377900,
    125933, 31369, 14529, 198383, 195697, 229744, 140469, 98115, 320081, 132308, 233676, 85078,
    261723, 152794]
private theorem eq7c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-2, 1, -1) (0, 1, 1)
  c7c0 = m7c0 := by decide +kernel
private noncomputable def c7c450 : List Nat :=
  [163252, 222680, 346276, 85227, 279406, 17333, 180005, 117158, 171031, 17412, 132502, 226518,
    201395, 16020, 239916, 305023, 350480, 163654, 284796, 190572, 116604, 273295, 208979, 230072,
    425024, 190606, 171322, 431125, 221509, 352000, 405759, 311983, 389583, 300745, 36889, 18327,
    32061, 352083, 431136, 194413, 190754, 113689, 190841, 201768, 105909, 431014, 431167, 234043,
    396057, 251103, 365649, 271692, 335885, 274191, 335219, 145228, 391229, 113908, 422247,
    309393, 182204, 315205, 86600, 230468, 241464, 244731, 425333, 262908, 244791, 213428, 62559,
    65860, 375493, 195531, 348910, 316260, 114046, 413109, 234154, 171779, 344482, 213537, 383654,
    305482, 87029, 171814, 235796, 322076, 213596, 344557, 428897, 253848, 202220, 209914, 295842,
    47293, 251310, 133634, 416770, 295858, 137982, 428363, 422121, 334953, 333855, 394570, 124039,
    263143, 422056, 133691, 334939, 202272, 332050, 416752, 19922, 426421, 318039, 110580, 224067,
    389207, 256516, 208585, 321174, 354859, 209980, 309627, 245015, 209996, 254763, 381870,
    327724, 274641, 126580, 237832, 380209, 350542, 422590, 431177, 146196, 313530, 332242,
    274723, 41572, 267769, 106232, 118943, 325915, 68882, 20509, 231880, 120314, 422306, 349349,
    409050, 402840, 417274, 328441, 306834, 102694, 385742, 331512, 361978, 89835, 314059, 237960,
    155257, 341972, 328469, 398059, 406199, 241587, 366157, 155334, 168766, 129056, 409116,
    347372, 392306, 391887, 228737, 41894, 319822, 22914, 114496, 297081, 120927, 336466, 8863,
    264512, 375000, 356303, 278561, 210296, 423318, 422349, 399898, 192734, 382285, 197127,
    422363, 370068, 386575, 198072, 293363, 361363, 416640, 360963, 222158, 155912, 342283,
    240164, 9029, 269295, 215686, 358765, 346228, 278607, 360998, 430804, 99645, 347601, 328697,
    314185, 259653, 411966, 23622, 207594, 376805, 203655, 431199, 361818, 297330, 366388, 90816,
    384825, 221001, 367034, 321900, 221816, 9457, 379792, 264797, 280194, 9474, 378236, 91044,
    401557, 232177, 49055, 312567, 412646, 349710, 365185, 193070, 333137, 370234, 60297, 121246,
    227481, 303466, 219537, 33690, 207775, 232321, 174421, 343649, 297612, 257625, 400316, 329042,
    9521, 91401, 47786, 248465, 174530, 211363, 99948, 404560, 353383, 310050, 234575, 246430,
    315631, 404621, 423824, 276844, 419601, 265134, 387419, 69214, 48773, 122231, 377021, 204477,
    134902, 42373, 269477, 258079, 62859, 260001, 238973, 78500, 324781, 135165, 162882, 357101,
    387471, 366793, 25632, 106777, 233072, 377120, 289854, 265803, 138478, 135369, 25738, 404765,
    335375, 146764, 382515, 409433, 146772, 430961, 346010, 422481, 377139, 138525, 321669,
    138996, 217097, 412489, 138554, 252622, 418638, 64337, 271983, 334314, 329360, 135593, 233218,
    279057, 122585, 391124, 384466, 122613, 135699, 61277, 122664, 233313, 406609, 148938, 242762,
    239322, 26128, 333584, 227708, 329497, 233353, 64378, 138623, 422504, 254619, 93595, 205117,
    246968, 93632, 422516, 226361, 353653, 157461, 93681, 100478, 142658, 298810, 122855, 26361,
    239438, 129100, 217432, 93745, 427662, 266274, 279231, 375234]
private theorem eq7c450 : m7c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-2, 1, -1) (0, 1, 1)
  c7c450 = m7 := by decide +kernel
private theorem eq7 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-2, 1, -1) (0, 1, 1) (c7c0
  ++ c7c450) = m7 := (fastChain eq7c0 eq7c450)
private noncomputable def c8 : List Nat := [9949]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-4, 3, -1) (0, 1, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat := [9949]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-4, 1, -3) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [9949]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-4, 3, -3) (0, 1, 1) c10
  = m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [9949]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-4, 1, -1) (0, 1, 1) c11
  = m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [9945]
private theorem eq12 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-2, -1, 1) (0, 1, 1) c12
  = m12 := by decide +kernel
private theorem sp12 : fastSparse 24 30 m12 maskTab R06.flagTab = true := by decide +kernel

private theorem done1 : Certified 23 29 dirs23 dirs29 (3,0,1) (-2,1,1) (0,1,1) R06.union m0 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq1
    sp1
private theorem done3 : Certified 23 29 dirs23 dirs29 (3,0,1) (-4,-1,-1) (0,1,1) R06.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (3,0,1) (-4,-3,-3) (0,1,1) R06.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (3,0,1) (-4,-1,-3) (0,1,1) R06.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (3,0,1) (-4,-3,-1) (0,1,1) R06.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (3,0,1) (-2,-1,-1) (0,1,1) R06.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (3,0,1) (-4,3,-1) (0,1,1) R06.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (3,0,1) (-4,1,-3) (0,1,1) R06.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (3,0,1) (-4,3,-3) (0,1,1) R06.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (3,0,1) (-4,1,-1) (0,1,1) R06.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (3,0,1) (-2,1,-1) (0,1,1) R06.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done12 : Certified 23 29 dirs23 dirs29 (3,0,1) (-2,-1,1) (0,1,1) R06.union m0 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq12
    sp12
private theorem done0 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,0,0) (0,1,1) R06.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done7
    done12

theorem complete : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,0,0) (0,1,1) R06.union 0 :=
  done0

end Sun273568.Quad.Geo8.R06.NegX
