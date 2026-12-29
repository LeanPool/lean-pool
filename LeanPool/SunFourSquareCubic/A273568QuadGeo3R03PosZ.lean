/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R03Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R03Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R03.PosZ
/-- Packed bitset 0 in the quad geo3r03pos z certificate. -/
noncomputable def certificateQuadGeo3R03PosZMask0 : Nat := sunMask% [
  "ffffff0a0d1ada09080f2f2a1a0f8f0a091f8a9f0f8a0f082a2b2a3e2baa4a09082a0d089f1919ffffff1a",
  "89192a2f2aea2b2f8aa9aaffffff8a8f8f822f8f060fcf1f1f9fffffdf028fffaaff8f220f8f362faf1f1f",
  "9f220f8f575fff2f1f8f029f9f223fbf02ff8f8aaf8fffffff420f07820f05068ff61f0f85020f56028f0f",
  "820f24031f07ffffff420f04ffffffb73f37224f0403af55020f24020f4ffeaf8cffffff8a0882fa08829f",
  "9b939ffc818a08b2cedfcf8a0f928e0c80ba3aa28a0880ee4cc49b1991ba08f48a889f8a09af8f088fceec",
  "88ffffff02080ac20820260a42ffffff060c12028c0f9f5f111b199132aa220a1800fa08005339f162080c",
  "f2881fa20a3002082g13/020903830801ffffff1208814e4c570f8c0f820f01171915332a23f64c45fffff",
  "f13191f2a180dffffff02082f0f090f8aa88fffffff020802820888266f22564cc54f4cf602a80f920f000",
  "21a00baaaaa2a2a62ffffff131b91ffffff4288f10208600f0f0f8aa888ffffff132802920f00160e0f120",
  "cc11259f212880f9f2f00120800723a22322a223208f2131f1132f88432f811333b33574c4f9aaca8fffff",
  "f135d53ffffff175f73135fd5337f77f3dd5f93ff51135d51b37f735f5f55f75d51337f73bbdddd13dd5f9",
  "bddf9337f7f9bfdg14/c30803070e02ffffff0b081203880f830f02030f02332a36030822271802131d1fa",
  "32a2603881f070c2f03f80f8ba8aaffffff0ffa028f18004f4e461f08830f0812ffccff8f2f020f0900ffe",
  "ffeef6e6f3f19111f59112f08041f88118f88a82ffa2f8faf88fffffff7899e93c9ff17cb9af3899b13cdf",
  "a1389bf93af981f89d8f7afbafbf99a378b9813bbf933999d53f9991f9bf81b999f9ba99cg12/8f0f000f0",
  "f0f1f0f810f0f12af8f8fcf4f440f0f003f2f2f1f0f042f0f001f1f312f0f0f4fff5f1f1fb10f0f0f8fef8",
  "8ffffff933f1b828f08474f4effffff8acf9a228f0ff68f08222f2afbafaaffffff2a0f08131f19220f0df",
  "fffff020f2cffffff8aaf88ffffff828faf828820068a22f6ccf552c93f02f82f828f200288f232fa2f028",
  "820fffffff39931268825028831828864228c2f8aa8a8ffffff02f8028aa802ffffff12a9f122a81202a80",
  "fe6ef6622aaff32aa3202f80c22bf0f13b9f162a80426f89102ac20f2aa2f8aa888ffffff333f339359151",
  "71b13131991131913ffffffd75fd5131d11333b33131951331911135915bb99bd1399111319311b191g13/",
  "8a888a8a889afffffffa8c898a889a8a898f8a8f888f88a9ffffff9ff999aa8898dfdddfaa8ccc9b9999aa",
  "aaaacecdcf8aa888ffffff8a889a8e999afe8a9a9ac8d9aa889a8a889faabffaaa8898baafbaaaaabaaa88",
  "989b9f9daa88fccecddd8a8aba8a889f8bfcf9ffffff1af882d21890361f8f3218a112189292ff8f921f80",
  "3f18843a3aa21218aff21880131999321ac4129891121ff0331caf9afe89fffffff31d13ffffff464e4612",
  "0ff102fcff028c0f820f000f0c00332ef2f20c00220e0457dd5f264c141f9d11020c20024c0fcefccfffff",
  "ff131bb3931b1b171b13131bf79b9b9b3b9b1f931fff131b13733b33575f57333b37ffffff331b1733fb33",
  "133bff931b3f9bbffbffffff820ff3820fffa61ff2928fff920ff2c6cfff8a8ff8920ff0fffffffa8ff8b3",
  "1ffff31fffaafffc828ff1921ff8820fff8afff8ffffff8efd0686fc02f6ff0f36fc8957fc56f6ff0ffeff",
  "a806fe0236fea226fe2236fe0f17fd1526fc0406fc3126fc2046fc2g13/1288f28a88c8ffaa4212f8c113b",
  "d5342ff4f8a8ff812984232ba63ffffff32ac4f1b9951228844028a510298604688ff8aa8c8ffffff13f91",
  "fc64c4446fe4612088102485202880fffffff131911322a22f228002f1800131d112238048a88118208603",
  "f3b3g13/220f02aaff88260f02ffffff2fff12fffffff64f00220f00ff2f26331f11ffffff331f1ff20f04",
  "22ff13230f60fa8fffaaaf88fffffffa8a8f9b99998e8a8e9a8889aa899bcecccfcecfcc8a89a8baaaaa8a",
  "8ac8fb888f9b9dd9aa8a8c9a88d98a8fa98a888g19/e30804272a23ffffff474c5647cc4f831f100f8880f",
  "bfa222388002308119b99f933085403c899232a2203f80f8ba888ffffff022802820f20ffffff120881020",
  "81622882f868ff00f280ff2fa26020800224882ffffff620f440288110608602208ffcaa889"]

/-- Packed bitset 1 in the quad geo3r03pos z certificate. -/
noncomputable def certificateQuadGeo3R03PosZMask1 : Nat := sunMask% [
  "ffffff0a090a8a09080f0f0a1a0f8f0a091f0a8f0f8a0f082a2b2a3a2b2a0a09082a09081b1919ffffff0a",
  "89192a2f2a2a2b2f8aa988ffffff8a8f8f820f8f060f8f1f1f9fffffdf028fff8aff8f020f8f322faf1f1f",
  "9f220f8f575fff2f0f8f028f9f020faf02ff8f8aaf8fffffff020f06820f04060ff61f0f85020f16028f0f",
  "820f04020f04ffffff020f04ffffff333f37220f04028f15020f24020f0ffaaf8cffffff8a0882fa08809f",
  "1b939ff8818a0892cecfcf8a0f808a0880ba2aa28a0880ee4cc49b1991aa08f48a889f8a08af8f088f8aa8",
  "88ffffff020802820800060a02ffffff02081202880f9f1f11131911322a22020800f208001319f1220804",
  "f2881f02082002080g13/020803820801ffffff120881464c570f880f820f01131911322a23f64c45fffff",
  "f13191f220805ffffff02082f0f080f8aa88fffffff020802820800262f22564cc54f4cf602880f820f000",
  "20800baaaaa222a22ffffff131911ffffff0288f10208200f0f0f8aa888ffffff120802920f00160a0f120",
  "8811208f212880f9f0f00120800322a22322a223208f0131f1132f80412f811333b33564c4f9aa888fffff",
  "f135d53ffffff175f53135dd1337f73f3dd5f93ff51135d51337f731f5d51f35d51337f73bbdddd13dd5f9",
  "bddf9337f7f9bfddg13/830802070a02ffffff03081203880f830f02030f02332a2203080223080213191f",
  "232a2603881f03082f03f80f8ba88affffff0ff8028f08004f4e461f08810f0812ffccff8f0f000f0800ff",
  "effe6f6e6f3f19111f19112f08040f88118f88a82ffa2f8faf88fffffff3899a9389ff178b9af389991389",
  "fa13899f938f981f8998f3afbaf3f9983389981399f933899d13f9991f89f813899f9ba998g12/8f0f000f",
  "0f0f1f0f810f0f128f8f8fcf4f440f0f003f2f2f0f0f002f0f001f1f112f0f0f0fff1f1f1f310f0f0f8faf",
  "88ffffff131f1b820f08464f4effffff8a8f9a028f0ff20f08222f2afaafaaffffff220f08131f19220f0d",
  "ffffff020f28ffffff8aaf88ffffff028f2f828820068a22f6cce502883f02f82f828f200288f032aa2f02",
  "8820fffffff3993122882502883102882002882f8aa8a8ffffff02f80282a800ffffff12a8f102a81202a8",
  "0fe6ef6622aaff32aa2202f80022af0f13b9f122a80402f81102a820f2aa2f8aa888ffffff333f33931911",
  "171b13131991131913ffffffd75f55131911333b33131911331911131911bb999d13991113193113191g13",
  "/8a888a8a8888fffffffa88898a889a8a888f8a8f888f8888ffffff9ff999aa8888dfdddfaa888c9b9999a",
  "aaaaacecccf8aa888ffffff8a889a8a8898fe8a9a9a88998a889a8a889faaafba8a8898baafbaaaaabaaa8",
  "8989b9f99aa88fcceccdd8a88b88a889f8af8f9ffffff12f882921880161f8f12188112189212ff8f921f8",
  "01f1880323aa212188ff21880131991321884129891121ff012188f9af889fffffff31d13ffffff464e461",
  "20ff102fcff028c0f820f000f0c00322ef2f20c00220c00575d5f220c041f9d11020c20020c0fcefccffff",
  "fff131b13931b13171b13131bf39b9b9b139b1f931fff131b13333b33575f57331b13ffffff331b1733fb3",
  "3131bff131b1f9bbffbffffff820ff2820fff860ff2920fff820ff2c6cfff8a8ff8820ff0fffffffa8ff8b",
  "31ffff31fffaafffc828ff1820ff0820fff8afff8ffffff06fc0286fc00f6fe0f16fc8146fc56f6ff0ffef",
  "f8806fc0036fe2226fe2226fc0f17fd1126fc0406fc1106fc2006fc0g13/0288f28a88c8ff8a4212f8c113",
  "995302ff4f8a8ff802884032aa62ffffff22884f1399512288440288510288600288ff8aa8c8ffffff13f9",
  "1fc64c4446fe4612088102081202880fffffff131911322a22f208002f0800131911220804028811020820",
  "3f3b3g13/220f02aaff88260f02ffffff2fff12fffffff20f00220f00ff2f22331f11ffffff331f1ff20f0",
  "422ff11220f20fa8fffaaaf88fffffffa888f9b99998e8a8a9a88898a889acecccfcecfcc8a8888baaaaa8",
  "a8888fa888f9b9999aa888c8a88998a8fa98a888g19/830800272a22ffffff474c5647cc4f830f000f0800",
  "f3fa220308002308019b99f9230804038811232a2203f80f8ba888ffffff020802820f00ffffff12088102",
  "081202880f820ff00f080ff2fa22020800220800ffffff220f040288110208200208ff8aa889"]

/-- Packed bitset 2 in the quad geo3r03pos z certificate. -/
noncomputable def certificateQuadGeo3R03PosZMask2 : Nat := sunMask% [
  "fffffffbddffdff98dffffff9affffeafbbf9fff9fffffffaaebaefeebafffffffaffdfc9ff9bdg12/aaef",
  "aefafbffaae9fffffffffeafff9fff9fffdfdfbg23/3e2f9fffffff9g24/7ff9fb63fbfffffff9eaf8ffff",
  "fffff8fff9ffff5ffaffeffffffefeffeg12/6b3fffffffff53fffdffffffff7ff7fffffff7bff7038ffcg",
  "19/afafafffaaaff9bbbfffefdafaaffeg11/8eaea8bbbaababg12/dfb9ffffffffbfbfffffff9f9fffcef",
  "eacfffffffaf8fffffaf2fffafag24/3bf9d1b3fb7f3bfffffffcddfff9f1g12/b2fa78f7f9g15/eefffef",
  "fe67g18/afff2ffffffff77f7ffbaafbf7g10/3f3g15/226a2f3f3bfffaeag11/efefffeeeffeffefffeff",
  "7f7ff7fffeffffffff6f7ef6ffeeef6g11/7f7ff7g12/7f7fffff7fffefeeeefffffffbfaffffff8fff9fa",
  "ffefefffa7bfffffa8ffffffffaaf8ffafa2ffffffffb9affffdg13/5ffb3b3ffffffffbbg33/777f77g12",
  "/dffdfdf77f77dffffdfffdfd7f7f77g12/dffdfd7f7ffffffdg14/dfff9bffbfbbffffff7f3b37g12/537",
  "f13g15/bdbdf3d1ffffffff7bd1f773d3f57fffffbb9bg10/bfafffaafffceeedff8fb6fabbffffeffffff",
  "ffcf3985ffffffeg14/99dffffffffbd9fcf88a8g20/bbff9ffbfffffbffffffffbfffff9ffbffffffff9f",
  "bbffffbg12/bff9ffbg14/9fbbffffffff9fbbg130/dfdffffffffbfffff3ff3fffffff333f3fffffbffff",
  "ffffb9fff9fdf9g13/575f7fffffffbbffbg13/dff8a9ff8babf7fcfd73eb3g13/3fbcf333fa2f3bfffbff",
  "ffffff99f1g13/38fedfffdff9fa8fdfffffffafffacffd66ffffffb2fff97fefff07fb0fffffff22afff3",
  "2abff03fffcabbfcf5fb9f1fffffffffdddf2bd28f2bbffcefdccfffffffbbffbdffdddff9b9b9ff9fdbbb",
  "bbbg12/9bbdf9bbbbbb9ffff9ffffff9fdb9g10/dff9ff9bb9bbdg15/af8fafff8fffffffffbfcffafaafa",
  "8bfbffffffff8fa8f9g12/aff8f8dfddg10/bdf9aeaafbfeffffafabfeffffffff88ffdffffffffaff9ff8",
  "ffbfbbffbffaffffffffbfa8ffbfafffbfffffffdcff9g14/dffbfaaffffffffdffcfffffffffbfbfbdffb",
  "93ffdfdff3fbfb33bbb3fbg10/7f7fd73b3bf313fffffbffdbg13/7bf97933ffff7g17/bfdfbfffffffffe",
  "ef9afff9effeffcfffcg16/efbfffff8abbfcddfffdfffffffffbdd98fbdec9bg40/bffbbbfffb3fffffff",
  "f3bb37ffffff77ffffbfbg27/bbbbffbbbg11/bffbag11/9fffffbfaffecg11/9faff1g32/bff79f3ff9dg",
  "18/efffe8ffef2ffffffbefef977fefef7g10/1efefa36ffff27g15/5g12/27fef956feg20/aff8ccffaae",
  "efff8fd3fbf777fffdfffffff1ffdd7bfba67ffffffffbcdg15/bfdd9fd97d5f98ff8fb8dcg25/6faff66e",
  "eff0ffa3fffffff373b3g13/bff9g16/bd3fb62a7f7g19/efffffffaaffafaag10/72g12/2a2f2fffffff7",
  "bfffbffffff3f3f3ffffffff7ff73f77f7ffffffffaffeeg12/9fff99ff9bdfbbfbfbbbbbbbg13/bbbbbbb",
  "bbbbfffffffb9bdfdfdddfffffffffbddb9f9fb99b99g25/5fffaffffffff676ef6c7feffffffff8fa8fcg",
  "18/df99fffffffff7fdfd333bff33fafffba9fffffffffbfbfbefff7cffffffb3f8f9f32e3f27fafffffff",
  "f2f6c1ff3fa3fffffffbfd9fag14/bd99260ff93f18ffffffff"]

/-- Packed bitset 3 in the quad geo3r03pos z certificate. -/
noncomputable def certificateQuadGeo3R03PosZMask3 : Nat := sunMask% [
  "fffffffbddffdff98cffffff9affffaafbbf9bff9fffffffaaebaefeebafffffffabfdfc9fd99dg10/bfaa",
  "efaefafbff8ae9fffffffffeafff9fff9fffdfdfbg23/362f8fffffff1g11/dg12/7ff9f363fbfffffff9e",
  "af8fffffffff8fff9ffff5ffaffeffffffefeffeg12/033ff7ffffff53fffdffffffff7ff7fffffff7bff7",
  "030ffcg19/afafafffaaaff9bbbfffef9afaaffcg11/8eaea8babaababg12/9fb9ffffffffbfbfffffff9f",
  "9fffcefeacfffffffaf8fffffaf2fffafag24/1bf9d133fb7f1bfffffffccdfff9f1g12/b2fa78f3f9g15/",
  "eefffeffe67g18/2fff2fffffff777f77fbaafbf7g10/3f3g15/222a2f3f3bfffaaag11/efefffeeeffefe",
  "efffeff7f7ff7effeffffffff6f7ef6ffeeef6g11/7f7ff7g12/7f7fffff7fffefeeeefffffffbfaffffff",
  "0fff8f8ffefefffa7bfffbfa8ffffffffaaf8ffafa2ffffffffb9affff5g13/5ffb3b3ffffffffbbg33/77",
  "7f77g12/dffdfdf77f77dffffdfffdfd7f7f77g12/dffdfd7f7fffdffdg14/dfff9bffbfbbffffff7b3b33",
  "g12/533f13g15/9db5f3d1ffffffff7bd1f573d3f57ffffdbb9bg10/afafffaafffcecedff8fb6f2abffff",
  "effffffff4f2980ffffffeg14/999ffffffffbd9fcf88a8g20/bbff9ffbfffffbffffffffbfffff9ffbfff",
  "fffff9fbbffffbfffffffffbffbff9ffbg14/9fbbffffffff9fbbg130/dfdffffffffbffbff3ff3fffffff",
  "333f3fffbfbffffffffb9fff9f9f9g13/575f7fffffffbbbfbg13/9ff8a9ff8aabf7fcfd73eb3g13/1fa8f",
  "333fa2f33fffbffffffff99f1g13/38f6dfffcff9fa8fdfffffffafffacffd46ffffff92fff96fef7f03fb",
  "0fffffff22afff32abff03fffcabbfcf1fb9f1fffffffffdddf2ad28f2bbffceedccfffffffbbffbdffddd",
  "ff9b9b9ff9f9bbbbbbg12/9bbdf9bbbbbb9ffff9ffffff9fd99g10/dff9ff9b99b99g15/af8fafff8fffff",
  "ffffafcffafaafa8bfbffffffff8fa8f9g12/aff8f8dfddg10/bdf9aaaafbfeffffafaafeffffffff88ffd",
  "ffffffffaff9ff8ffbfbbff9ffaffffffffbfa8ffbfafffbfffffffdcff9g14/dffbfaaffffffff9ffcfff",
  "ffffffbfbfbdffb93ffdfdfb3fbfb333bb3f3g10/7f7fd73b3bf313fffffbffdbg13/7bf93131ffff3g17/",
  "bbdfbfffffffffeef9afff9eefeff8ffecg15/befbfffff8abbfcddffddfffffffffbdd98fbce89bfdg38/",
  "bfbbbbfffb3ffffffff3bb33ffffff77ffffbfbg27/bbbbffbbbg11/bffb8g10/e9fffffbfaffacg11/9f2",
  "ff1g32/bff39f3ff9df7g16/efffe8ffef2ffffffbefef977fef6f7g10/06fef236ffff27g15/5g12/26fe",
  "f956feg20/8ff8ccffaaeefff8fd3fbf775fff5fffffff1ff9573fba67ffffffffbccg15/bf551f997d5f9",
  "8ff8fa8ccg25/6faff666e7f0ffa3fffffff373b3ffffffff7ffffbff9g16/bd3fa62a7f7g18/eeffeffff",
  "aaffafaag10/32g12/222f2fffffff33fffbffffff3f3f3ffffffff7ff33777f7ffffffffaffaeg12/9fff",
  "99ff9b9fbbfbfbbbbbbbffffdfffffffbbbbbbbbbbbbfbfffffb99dfdfdddfffffffffbdd99b9fb99b99g2",
  "5/5fffaffffffff676ef647feffffffff8fa8fcg18/9f99fdfffffff7fdfd333bff33fafffba8fdfffffff",
  "bf9fbefff7cffffffb2f8f9f22a3f23faffffffff2f281ff2fa3fffffffafd8fag14/bd99260ff93f18fff",
  "fffff"]

/-- Packed bitset 4 in the quad geo3r03pos z certificate. -/
noncomputable def certificateQuadGeo3R03PosZMask4 : Nat := sunMask% [
  "g40/dg192/5g17/eg38/7ff7g13/7fffdg86/dg50/6g37/7ff7f7fffffffffdffffff7g13/7fffdf7g26/6",
  "7g18/efff7g20/7g10/7f7g16/77fff7f7g69/6g11/7g51/cffffffffeffffff7fffffffdg14/eff6fffff",
  "ffffdfffffdg64/77f7g20/7ff77g11/d7f7ff7g18/7f7g25/dg15/7f7g39/7g16/7ffff77g21/eg48/eg3",
  "4/dg265/7ff7g33/dg49/eg12/dffff7g19/77ff6f7g16/7g13/7fffdg24/efffe6g11/dffffffefffdg19",
  "/7ffffdg11/7g11/dfffffdg390/7fffff7g76/dffffffeg29/efffcdg17/dg58/7g19/77g58/eg22/eeg8",
  "2/eeffffeg11/dfffffeg24/67g15/7g13/7fffd77g22/efffcg12/dg10/dg17/6g11/dg18/dfffffdffdg",
  "45/6fff7g51/7g31/eeg17/eg24/7g11/7f7g14/7ff7g85/dg74/7g36/dg21/77g22/efff7ffffffff7fff",
  "ff77fff67g17/7ff7fffffffffdg22/77fff7g11/"]

/-- Packed bitset 5 in the quad geo3r03pos z certificate. -/
noncomputable def certificateQuadGeo3R03PosZMask5 : Nat := sunMask% [
  "g15/bg17/bbfbfffbg30/ebg29/bg17/bfffbfffffffbg25/bfbfffffffbg24/7ffffff3fbg21/afffffff",
  "f7g14/eg17/bg23/7ff7g12/33bg32/bg18/eg16/bg23/bg47/6g30/bbfbfbffffff3bg15/7g13/3fb7bg2",
  "4/effeg20/efff7g20/7g10/bfbg15/337b3ffffffffbfbg11/efffffeg11/eg32/6g11/7g17/7g26/afff",
  "fffeffffffffefefffb7bfffffbg10/bffffefe6ffffffffbbag18/7ffb3b7ffffffffbbg34/77f7g20/7f",
  "f7g13/7f7ff7g46/bbg14/3b3g14/bffbbg17/bff3fbffffffff7bf3ff77g10/bbfbg10/bfag20/abbg15/",
  "bbbfffffffeg14/bbfffffffffbfbfffbbbbg20/bbfffffbg23/bg10/bbg17/bfffffbg16/bbg10/bbg178",
  "/bfffbg29/bg20/aebfffffffffefff3fb3g13/bffffb77ff6f7g14/bf3g13/3g10/bffbg13/aefffeeg11",
  "/bffefff2fffbg19/2ffffeg11/bg14/bfbbg129/bfbfffafffffffffbfeffffbbffabfbffffffffbfbg15",
  "/affafag14/bffbffbbffffffffbg138/7fffff7bg21/7fffff3g24/7ffffb77g26/bg12/bffffbffffffe",
  "g28/babffeg15/bffbbfbg48/bbffffb3ffffffffbbbbfffffff77g54/bffbeg40/bg65/ebffefaffffffb",
  "efefbfffffff7g10/bg28/7g12/b7fffbg106/7g49/affbg29/bg20/bfbbg22/efffffffaeg30/bbbfffff",
  "ffff7bg10/3f3fbffffffff7ff7ff77f7ffffffffbg53/bbffbg13/bbbg16/bfffbfbfbg61/bfbbg22/bbg",
  "14/3f3bg10/bbg14/eg11/b3fafbf33ebf67g10/bfffbff7feffffffffbffbfag18/373ffbg12/"]

/-- Packed bitset 6 in the quad geo3r03pos z certificate. -/
noncomputable def certificateQuadGeo3R03PosZMask6 : Nat := sunMask% [
  "fffffffbffffdfff9dfffffffbg10/dfff9g17/bg44/bg106/dg82/7g11/7dffffdg29/bfffffbg31/bfff",
  "bg17/bg29/dfffffffbfffffffff7fffffbg31/3g21/7g13/7g32/77g22/bg50/7ff7ffffffffbg39/7g41",
  "/7g46/9fffffbg17/9g98/7ff77g22/77g17/7g12/dg29/dfff9fffffbbg10/37g40/bg14/7g11/bg20/bf",
  "ffffffdffffbffffbg55/dffffdg250/dffffffffbfffff3ffbg17/bg32/7ff7ffffffffbffbg13/dfffb9",
  "ffffbbf7fffdf3ff3g20/3ff3g18/3g13/7fffdg19/bffffdfff77fffffff3fff9ffffffdfff9g14/bg11/",
  "bffdffffff3g11/df7ff7dffffffdfffddg228/dg11/dg77/dg27/dffffffbfffff3g35/bg17/7g25/bfff",
  "bg12/dbfff9ffffffdfffdg18/bfffffffbffddg17/ddg57/bg62/bg15/bg24/dg83/dffffbg37/7g35/7f",
  "ffdg29/dg11/dfffff7g53/dffff7dg11/dg36/dfffbg53/7g29/bbffffbbg10/73g40/bg12/3ffff7g224",
  "/bg20/7dfffffff3fff9f3ff3ff7g17/3ff3g12/bg17/9f7fffdg12/"]

/-- Packed bitset 7 in the quad geo3r03pos z certificate. -/
noncomputable def certificateQuadGeo3R03PosZMask7 : Nat := sunMask% [
  "fffffffbddffdff99dffffff9bfffffbfbbf9fff9fffffffbbfbbffffbbg13/9ff9bg13/bbffbffffffffb",
  "f9g22/dfffbg23/bfbf9fffffff9g27/dfbfffbfffffffdg13/dfffdffff5ffbg28/b3g23/7ff7ffffffff",
  "bfff9b9ffdg42/bfbg17/bfffbfffffbg25/bg15/dffffdg15/bf3fffbg26/bbf9d9b3fb7fbbfffffffddg",
  "19/bbfbg31/7g18/bfffbffffffff77f7ffbfbfbf7g28/bbfbbffffffffbfbg34/7ff7g17/7g20/7g40/bf",
  "bffffffdfff9g10/b7bfffffbdg11/dffbfb7fffffffff9bffffdg13/7g14/bbg34/77f77g12/dffdfdf7f",
  "f7g10/dfdff7f77g12/dffdfdfffffffffdg14/dfff9bffffbbffffffff3b37g12/d37f13g16/dbdf3d3ff",
  "fffffffbd9ffffdfffffffffbbdg17/bbfffffffdffbffffbbbg13/df7995g32/bd9fdf99b9g21/bff9ffb",
  "g14/bfffff9ffbffffffff9ffbg17/bffdffbg14/9ffbffffffffdffbg130/dfdg17/bg17/bfffffffff9f",
  "ff9fffbg15/dg13/bg21/9bbbf7fffdf3fb3g13/bfbff3b3ff3g15/bbf3g13/b9ffdg19/bfffbdffdf7fff",
  "ffff3fff9ffffff97ff9g13/b3fbff93fffdbbffdfdffff3fffffffffdddfbfdb9ffffffdfffddg12/dffd",
  "fdffffff9ffbg20/9bbdf9ffffff9ffff9ffffff9fdbbg10/dff9ffdbbg237/bfbffff9fffdfdff7fbfbf7",
  "ffb3g14/7fd7fffbg13/bg14/bfbg26/bfffbg12/9bfff9ffffffdfffdg18/bfffffbbbbfddg16/d9bfbg5",
  "4/bbffffffff3bb37fffffff7ffffbfbg47/bffbg24/dg11/dfbff1g32/bff7dfbff9g24/9ffff3g13/7g2",
  "8/b7g15/7g17/9g41/dfffff7ffffdfffffffdffdd7g15/ddg19/dffdfdffffffdfffddg25/7fbfff7ffff",
  "9ffbbfffffffb73b3g13/bff9g17/d7fbfbg31/bbffbfbbg10/73g12/bf3f7g12/bffffffbfbfbg12/3g30",
  "/dfff99ff9bdfbbfbfbbbbbbg14/bbbfbg18/dfddg10/bffb9f9fbg30/dg30/9fbffdg18/dffbg13/dbbbb",
  "fffffffffbbbfffffffffbfbfbffff7dffffffb3fbf9f33f3fb7fbffffffffbf7f1ff3fb3fffffffbffbfb",
  "g18/bf9ff9g12/"]

/-- Packed bitset 8 in the quad geo3r03pos z certificate. -/
noncomputable def certificateQuadGeo3R03PosZMask8 : Nat := sunMask% [
  "ffffffdfddfffffbabffefaa9fdffffffbbf9fdf9fffffffbffbbbfffbbfffedf9ffcda89fd999g12/afef",
  "aaffffffbff9bg13/9aff8fbe9fcf1f1g16/effff329f9f3fffbf9f3fffbaffffdfdfff3f1f8ff7ffdfb23",
  "fbfffffff9bbfffffffffc38ff7d7ff55af8ffe1f1ff5f32fff03cf0fc74f6483ff4fffffff53fff5fffff",
  "ff77f77676f37f7bf57934f2cg19/afffafeff8fbf9f9bbffffdfebfbfeedfcfffdffffe9f8fbbffbfffff",
  "ffeedfcffbff9fbfdffdffbg19/9dg13/2f962ee8bceg24/9b99d932fb6e0afdfffa89cfffffff66cd4dff",
  "ffffa28b78g18/eaabfba3feffffffffbaaafffefe7f6fee6fe66f6777ff7ffbfafff66ef7g12/2e3f2fff",
  "ffffa22a2fffffffbbfbffffffffeeabfeeefbbaaeefbef6eefffffffffeaefffeef7626fa32befabe2eae",
  "f3ffffff7fbbfbfffffff7bbf3aeaeffffffffbfbbbg13/9fffcffe8fcf9adefffbfbffba9fcfdfefeffec",
  "fcffafaefbfbeffba8affdfdfffbefacffffbg14/9bbg10/3g10/dffffb13fff5f37f7ffffffff7ff779bf",
  "dd9b3ff7f5ffff5fffdd9337f73bffddfffffff9bfdf9ffffff9ffdg14/d3f8039ffe8afffffffb2a3ffff",
  "fffff4f6693cf02g12/bfbe8a931d1fb7fa27f7bf1ff74cffffffffbbbdbfffffffcffff2effb2fcfcece1",
  "ffaffffeeffffffffefefee9fd911ffffffef6effbff9993f7b332f48fdffbb958f88a8ffffffdfffddfff",
  "ffff7fdfe93fdff9fcf9af38ffbf3efff938fbfd7effc9f8ddff7ffbffbfdfabf8f98dbbfffbffd9df7ff9",
  "99f9ff8ffffff9bbdbdg16/57ff9f9ffffff3ff3fffff9fbfff5f77ffbf33ffff3fff7ff7ff9ffbff5ff3f",
  "f9f1fffff5fff1fbbg18/dffffbcffffacfcfeeg12/2fafefffcf7e2faf6fffffeeffffffafafca1f7f5be",
  "fcfcfffffff8f8feeffffff9fbfffffffffd39fffc2f8ff8e8aaaf7cef5f2ebbf46fe6fc6cf7c0f88f232f",
  "f2f56edfcfffffff7993166cd65f7ff75f2a86cffffff9fb9bdfffffffafffadffddfffffff52bff9f6eff",
  "f02ff8ff6efeeffffff32fbbe02fdfcaaff8f53fff9eea98df7fb9982adb8ffffffbbbbg14/9bf9bdfffff",
  "f9f9bg14/dfdffd9b9d99ffffff9fbdffffffff9bdb9fbfbbbfffbbbf9b9db9g18/cef9fa8af8fafffffff",
  "b8ef9faaaff8a8bffceffff9f99f9ffffff9ffdfbafa8fadfddffaeccfdffbbf9eaaag128/defff2dfff94",
  "fe9fcf3ffff1f7ffbfffffffd65ff43f9f843fffbf167ffffe9f88ffffff36ffc5ffffff967ff8g19/3bff",
  "3g12/122ff1f2ffff22af0ff6ff640faf80f3fffef22ff4aaaf8c57ff5f266f15ffff11a22f2eg18/df9bf",
  "f93fb1b9f9b9f575ff7fffbbf3bfb9fd7ffff339b17ffffff777ff7bbbbbfffffff371b57ffffff9bfbg20",
  "/c28ff3caffffeebffaf2effff77fffd6cfffeefffed28ff1fffffffeeffcg12/eefffdf7fff5d31ffdfff",
  "ffffbfffdffffffcefdfe96fe02feffbfb6fef9f7ff7ff6ff0ffffffdc6fe0g13/befe8fd7fdd5g13/6fc2",
  "8g20/cff6ffffffffefcefffff5ffffff7fff5fcfcffc5fdff7g14/efcfffffff6fcf55fffff7cfff6dfff",
  "fffdfffddg18/ceffcebeeafbfeefffafaaefffffffbfbbfbffffffffadf8bf99d9ffffffeebaefffffffa",
  "eaafag18/eeeff7aaffaaaeaffag10/3ffffffff66ff622af2fffffff3b3ff3ffffff733f3ff66f67f7ff3",
  "3f33f7bffffffbbbfbffffffffecfffdfffddcececedecefdfffffffecedfcecfeceeefeefefeeeeeeefcf",
  "fcecfdfddfdefceedffffddcecfeg25/effff5fffafbffffffff7efffffeffef5ff60f8af0g18/9f9bf93f",
  "0af5fffbf9ef6efeffffffffbbffffffffcff9fbc2ff3fffffff521afdf2ba3f629affffffffcfb80ff3fa",
  "2edbbdf9ead99affffff66ffcdffffffc618f9g12/"]

/-- Packed bitset 9 in the quad geo3r03pos z certificate. -/
noncomputable def certificateQuadGeo3R03PosZMask9 : Nat := sunMask% [
  "ffffffdfddfbfffbabffefaa9fdffffffbbf9fdf9fffffffbffbbbfffbbfffedf9ffcd889fd999g12/afef",
  "aaffffff9ff9bg13/92ff8f9e9fcf1f1g16/effff329f9f3fffbf1f3fffbaffffdfdfff3f1f8ff7ffdfb23",
  "fbfffffff9bbfffffffffc38ff7d7ff558f8ffe1f1ff5f32fff038f0fc74f6403ff0fffffff53fff5fffff",
  "ff77f77276f37f7bf57930f2cg19/afffafaff8fbf9f9bbffff9fabfbfeedfcfffdffffe9f8fbbffbfffff",
  "ffeedfcffb9f9fbf9ffdffbf9g17/9dg13/2f960ae8bcag24/9b99d932fb6e0abdfffa89cfffffff66cd4d",
  "ffffffa28b78g18/eaabfba3faffffffffbaaafbfefe7f6fee6fe66f6777ff77fbfafff66ef7g12/2e3f2f",
  "ffffffa22a2fffffffbbfbbfffffffeeabfaaefbbaaeefbaf6eef7fffffffeaafff6ef7626fa32befabe2e",
  "aef3ffffff3fbbf3fffffff7bbf3a6aaffffffffbfbbbg13/9fffcffe8fcf9a9efffbfbff9a9fcfdfefefd",
  "ecfcffafaefbfbeffba8aff9b9fffbefacffffbg14/9bbfffffffffd3g10/9ffffb137ff5f37f7fffffffd",
  "7ff779bfdd9b3ff7f5ffff5fffdd9337f73bffddfffffff9bfdf9ffffff9ffdg14/d3f8039ffe8afffffff",
  "b2a3fffffffdf4f66938f02g12/bf988a931d1fb7fa27f7bf1fd74cffffffff9bb9bfffffffcffff2affb2",
  "fcfcece1ffaffff6e7fffffffefefee1f9911ffffffef6effbff9993f7b332f08f5ffbb118f88a8ffffffd",
  "fffddfffffff7fdfe93fdff9fcf9af38ffbf3efff938fbfd7effc9f8ddff7ffbffbfdfabf8f9893bfffb7f",
  "d9df7ff999f9ff8ffffff9bbd9dg16/57ff9f9ffffff3ff3fffff9f9fff5f77ffbf33ffff3fff7ff7ff9ff",
  "bff1ff3ff1f1fffff5fff1fbbg18/dffffb8ffffacfcfceg12/2faf6fffcf7e2faf6fffffeeffffffaf8fc",
  "a1f1f5befcfcfffffff8f8feeffffff9fbfdfffffffd39fff82f8ff8e8aaaf7cef5f2eb3f46fe6fc6cf740",
  "f88f232ff2f56edf4fffffff3993166cd65f7ff75f2886cffffff9bb9bdfffffff2fffadffddfffffff12b",
  "ff9f6efff02ff8ff6efeeffffff32fbbe02fdfcaabf8f13bff9eea98df7fb9982adb8ffffffbbbbg14/9bf",
  "99dffffff9f9bg14/dfdffd9b9d99ffffff9fbdffffffff9bd99fbfbbbfffbb9f9b99b9g18/caf9fa8af8f",
  "afffffffb8ef9faaaff8a8bffceffff9f99f9ffffff9ffdfbaf88fadfddffae8cfdffbbf9aaaag128/deff",
  "f2dfff90be9f8f3ffff1f7ffbff7ffffd65ff43f9f843fffbf163ffffe9f88ffffff36ffc5ffffff961ff8",
  "g19/3bff3g12/122ff1f2ffff02af0ff6ff640faf00f3fffef22ff0aaaf8c57ff5f266f15ffff11a22f2ag",
  "18/df9bff93fb1b9f9b9f575ff7fbbbbf3bfb1fd7ffff139b13ffffff777ff7bbbbbfffffff371b17fffff",
  "f93fbg20/c28ff3caffffeebffaf2affff77fffd6cfffeefffed28ff1fffffffeeffcg12/eefffdf7fff5d",
  "31ff9fffffffbfffdffffffcefdfe96fc02feff9fb6fef9f7ff7ff6ff0ffffffd86fe0g13/befe8fd7fd55",
  "g13/6fc28g18/dfcff6ffffffffefcefffff5ffff7f5fff5fcfcffc5fdff7g14/efcfffffff6fcf55ffff7",
  "7cfdf6dffffffdfffddg18/ceffcebeaafbfeefffafaaefffffffbfbbfbffffffffadf8bf99d9ffffffaeb",
  "aefffffffaeaafag18/e6eff7aaffaaaeaffag10/3ffffffff66ff622af2fffffff333ff3ffffff333f3ff",
  "66f67f7ff33b33f7bffffffbbbfbffffffffecfffdfffddcececedecefdfffffffecedfcecfeceeefeefef",
  "eeeceeefcffcccfdfddfdefcecdffffddcecfeg25/effff5fffafbffffffff7efffffeffcf5ff60f8af0g1",
  "8/9f9bf93f0af5fffbf9ef6efeffffffffbbffffffffcff9fbc2ff3fffffff521af9f23a3f629affffffff",
  "4fb80ff3fa2edbbdf9ead99affffff66ff4dffffffc618f9g12/"]

/-- Packed bitset 10 in the quad geo3r03pos z certificate. -/
noncomputable def certificateQuadGeo3R03PosZMask10 : Nat := sunMask% [
  "g33/bbfbfffbg30/ebffbbg25/bg17/bfffbfffffffbf3g22/abfbfffffffbg24/7g17/bg12/aff7fffff7",
  "afaffeffffffffefffffeg35/7ff7fffffff7bff7bbg36/bffbffffffffbfffeg12/ebg35/bg38/2fffbg2",
  "6/bbfbfbffffff3bfffffbfbg21/bfbfbg20/efffaffeg20/efef7g16/efff7g28/bbfbbffffffffbfbg19",
  "/affefbef6eeg20/aefebefffeff6ffffbffffff7fbffbfffffff7ffffbfbfffffffffbfbfbg17/efffffe",
  "ffefffffbfbffffbg10/eefeffefeeffffffffbaag33/bbg28/7fffff77f7g20/7ff7g13/7f7ff7g46/bbb",
  "fffbbffffffffbbbg13/bbffbbg16/bbff7fbffffffff7bf3g14/bbfbg12/3g15/bg23/bbbg18/7ffbb7ff",
  "ffffffbfbfffbbbbg23/eg11/ef7g29/7fffffffffeg19/7g148/efeffeg12/2fafffffffffafag17/affa",
  "bffffbg12/bfbfffffffffbfbg18/afffffeaffffefff3fbbg13/bffafb76ff6f77g13/bfbg13/bfbfffff",
  "fffbffbg13/ag14/bffbffefff2fffbg19/2ffffeffffaf7ffffbg14/bfbbg131/bg13/bafffffbfffabaf",
  "ffffffffbfbg15/effffag17/bfbbg139/bfffbfffbffffbf7ffbg19/7fffff3fffffffffbg19/bg25/bff",
  "bg12/beafffffffffefeg26/eebffag17/bbbfbfbg21/bfffbffbbbg15/bbffffbbffffffffbbbbfffffff",
  "77g54/aff3efffffefbffaf2eg10/7eg10/aeffbg31/7fff7fbg11/bg15/ebffe22ffffbfbefefbf7ff7ff",
  "7ff7g10/eag24/7g16/bbg48/7g31/eg75/afebg25/afffbfbg20/bbfbg23/7ffffaeffag28/aafeffffff",
  "ffbg12/3fbffffffff7ff3g37/efeeeffeeeg10/efffffffffefefeeg14/efeg58/afbg24/affafag20/bb",
  "fbg11/bg14/bbg14/efffbffffffff27ffff3bebf67bfffffffffeffabff7feg11/bfag20/bffbg12/"]

/-- Packed bitset 11 in the quad geo3r03pos z certificate. -/
noncomputable def certificateQuadGeo3R03PosZMask11 : Nat := sunMask% [
  "g95/eg36/7g29/7g23/7ffffff7g29/7g28/e7fffffffffeg13/7g17/7fffff7fffff7fffeg48/eeg130/6",
  "efffffeg10/76g11/6fffeg19/eg17/efeffffffff6fffffeeg13/efff6g16/6eg11/eg41/6feg27/efefe",
  "6eg10/7g12/7fff7feg41/eg29/eg13/efffffffffefeg50/77g17/7fff7fffffff7ffff7g11/7ffff7g11",
  "3/7f7fffff7g40/7g47/7g16/7g25/7g29/7fffff7fffefffffff7g15/eg13/7g69/7g96/6g10/eg11/eg1",
  "1/e7fffffeg36/7g19/eg15/6g10/76ffff76g17/6fff7f7fff7f6g41/7g10/e7fffff7fffefffffff7fff",
  "e77g10/7fffffeffffff7fffffffffeg127/eg28/efffffeg23/effffeg19/eg148/7g18/7fff7g12/7g17",
  "/77fff7g60/eg10/eg18/effffeffffffeg16/eg127/6g17/6g11/6fffffefffeg30/effffff7fff7g25/e",
  "g17/7g11/6g29/efefffffff7g13/6fffeg48/7g10/eg30/6ffff7g49/efeffffffffeg41/eefeg69/6fff",
  "eg31/6fff7fffffff7g53/effffeefffeg12/eefffffffeffffffffeffefffffffffeg63/eg30/7g16/eg3",
  "6/76g10/66g17/7fffefffffffefffeffffff66g11/6g16/"]

/-- Packed bitset 12 in the quad geo3r03pos z certificate. -/
noncomputable def certificateQuadGeo3R03PosZMask12 : Nat := sunMask% [
  "ffffffffddfffffbfbffffffdg11/9fff9fffffffbffbbbfffbbffffffdfffffbfff9bbg12/bffffbfffff",
  "fbff9g14/9fffffffdg27/b79f9fffffbf9g11/dfffffffdfffffffdg13/9g12/39ff7d7fffdffbg27/bbg",
  "11/3fffdg13/7ffffffbfff9bdffdg32/bfbg15/dg11/9fbfbfffbg17/bfffdfffffbg19/bdg13/7fbfbg3",
  "0/bbf9d9b3fb7f9bfffffbf9dffffffff7ff7fffffffbbfbg21/bbbfbb7g35/7ff7ffbfbfff7g28/bbfbbf",
  "fffffffbfbg11/bfffffbfbffffbg15/bfffffffffbffbf3bffbffbffffbfffffffffbfbg12/bfbfffffff",
  "ffbfbbbg17/dfffdg17/9fdfffffffffdfdffbfbg10/9g34/bbg10/7g17/7fff5g18/dffdfdf7ff7fdffff",
  "dfffdfdffff7ffffdffffffffdffdfdffffffdffdg17/ddbffffdbg25/3fff3g16/dbfffdfffffbffffbfd",
  "ffffdfffffffffbbdg18/7fffffffdg23/dfd991g15/bd9fffffffffbffffbb95df99b9g24/9fffffffdg1",
  "5/9fdfffffffff9fdg21/dg17/9fdfffffffff9g133/dg15/bfbfffffffffbfbf7g15/bfff9fff7fffdfdf",
  "ffffffbf9g35/9bbbfffff5g18/9f9ff3b3ffbfd7fffdfffffffffbfbf7dg10/bbbfdffffff9fbffdfffff",
  "ffbfffbdffdffffffffd7fffdffffff93ff9g13/b3fbff93fffdbbffdfdffffbg10/ddfbfdb9g24/dffdfd",
  "ffffffdg23/9b9ff9ffffff9g11/9ffbbfbfbbbffffbff9ffdbbg239/3ffffdfffdfdffffff7g22/d7g14/",
  "9fdbfffffff7g15/bg19/bg32/9g25/bbffdfdg15/9fbbffbg128/79ffbffffffffbffbf7g11/7dfffffff",
  "ffdf9ff1g35/7df9ffdg24/97ff5bffffbg14/7ff9g11/3g41/b9g41/5g10/dfffffffdfdff7g16/dg11/5",
  "fffffffdffffdffffffdfffdg37/bffbg26/bff9g10/bbffffffffbfbbg25/7bffffbffbffbg24/b3bf7ff",
  "fffffbbfffbg10/bff77f7fffff73g13/bg12/dfffdfffddffdfdg15/dfdg31/dffdffffdfffffffdfdfdg",
  "32/dg30/9f9bfdg21/bg11/bfdg14/bbg11/bfbf7ff7ffffffff7fffdfffffff79bg12/3ff3fb3ffffffff",
  "fd9fbfffffff7ffdfffffffff9ff9g12/"]

/-- Packed bitset 13 in the quad geo3r03pos z certificate. -/
noncomputable def certificateQuadGeo3R03PosZMask13 : Nat := sunMask% [
  "fffffffffdg13/edg46/efffdg19/efffffffffdg14/dg11/5g35/dg11/dfffff7g35/e7fffff7ffffefff",
  "feg24/dg12/7g11/7fffffffff7f7fffffffffcg78/eg40/dg13/6g37/dff77ffff4efffffffdffffffff7",
  "6g11/eg22/eeffffe7feg23/eg17/efffeg63/eeffffeg24/effefefffeff6g28/7g37/efffffeg11/eg11",
  "/efffffeg13/efffffffffeg35/7g10/dffffff7fff5g25/7ffff5ffffffffdfdf7fffffffdg13/dg24/d7",
  "fcffdffefeg24/dffffeg15/efed7fffffffef7f7g46/7ffeg32/eg17/6ffefffffff7fffffeg21/dfffff",
  "dg35/dg53/dg122/cffffecffffeg24/eg17/effffedg22/eg19/7ffffe7ffffeefefff7fef5fffffff6fe",
  "ffffffffcffefff6ffff5g12/7fffff6fff7f7fff5fefffcffffffdffffdfffffffeffffdffdffffffff56",
  "fffdfffffff6g17/6ffff56fffffeffffd7ffffeffdfdf7fffdfefffcg126/eeffffcefffeg11/dfffffff",
  "eg10/dffffdffffffdfffffeffffeffffffeefffdfffffdfeg153/7g31/7g17/7fff7g31/7g17/6g35/6ff",
  "ffeeffffd7ffff66g11/eg131/7ffffcg12/7g11/7g10/dg29/effffff7fff7g30/d6fffefeg17/6g10/ee",
  "feg15/efefff7g21/cg41/5g18/dg29/6ffffdg11/dffffffdg23/eefffefefeg11/eg29/dfdffffffeefe",
  "fffffffffeg28/eefffeeeg40/7g18/6fff7g31/effffdffffdcefefeg13/efeffffffffeefffeffffffee",
  "g10/dffdffeffffdfffffffeg33/dg30/cffefcg24/7ffff7fffffdfffffeg18/effdffc6g10/56fffdfff",
  "ffff6feffffffffcffcfff7feffdfffffeefdfeffffff66fffdfffffffefffdg12/"]

/-- Packed bitset 14 in the quad geo3r03pos z certificate. -/
noncomputable def certificateQuadGeo3R03PosZMask14 : Nat := sunMask% [
  "77fff764f5ffddfdfd4cf5f4g12/c4g10/c4f5f455fdf744f5f5ffffff44fdf6g12/44f5f4ffffff66f5f4",
  "75fff5ccfdffccfcfc44fcfc4ff4f4ffffffc4f4ff44f4f444f4f46ff6fe44f5f546f4f444f4f44ff4f455",
  "fff566f6feg13/5ffffc4ffffdcfffde4fffcc4fffcffffffc4fffff4fffcf7ffffc4fffcc4fffdf6fffcc",
  "4fffceffffcd5fffdd6fffcffffffc4fffdfdfffdfefffffdfdfdfcfdffecfcfcffffffecfdffeffcfcfcf",
  "cfdecfcfdfffcfdeefcfcfcfcfffffdfdfdfffdecfcffffffffedfffcfffff74ff5ffcffcfefff4f6g12/c",
  "ff4ff4ff4fe4ff4f66ff6f64ff4f7fff4f6ffffff5ff4f65ffff76ff4f6ffffff4ff5f677fff5ccfdffccf",
  "cff44f4f466f6ffffffffc4f4ff66f6fe44f4f445f4f444f4f54ff4f4ffffff44fff45ffff544f4f4fffff",
  "f44f5f475fff5ffffffccfdfc44f4f444fcf4fffffff4ffffccfcfc44f4f444fcf444f4fdffffff44f4fcf",
  "fffff55fff54cf4f4ffffff55f5f5fdfffdfdfdfffefcfdfcfcfcfcfdfefffffffcfffffcfcfcfcfcfcfcf",
  "ffcfcfcfffefcfcfcfcfcfcfcfdfdfffdfcfcfcfffffffcfffcffffffcdfdffcdfdfe4df5f4c5f7f4g12/6",
  "7f7f6ffffff45fdf445f7f54ffff445f7f475f5f455fff5ddfdfcg13/5fff5d5fdffccfcfcc4f6f4c4f6f4",
  "ffffffc4fcffe6f6f6c5f5f6c4f6f4c6f4f5c6f4f4c4f4f4fff6f4d5ffffc4f4f6ffffffe4fff47ffff544",
  "g10/44f4f6c4f4f4ffffffccf4ffcefcfe44f4f444fcf444f4ff46f4f444f4ff44f4fcf5fff554f4f4ffff",
  "ff44f5f4fdfffffcfdfffcfcfffcfffefffcfefffffffcfcfffcfcfefcfcfefcfcfffcfcfffefcfefcfefe",
  "fcfffefdfffffefefffffffffcfffefffff75ff5ffdffcfc5ff4f4g12/dff4ff5ff4f45ff4f47ff4f45ff4",
  "f55ffef4dffcfcdffcfe5fffff5ff4f4ffffffdff5f67ffff75ff5ffcffcfe4ff4f6g12/eff6ffcff4f64f",
  "f4f6fff4feffffff6ff5fe5ff5f74ff4f6ffffffdffcfeffffff6ffff675fff544f5ffccfcfc44f4fcf4f4",
  "f4ffffffc4f4ff46f5f444f4f4c4f6f44ff4f54ff4fff5f5f5f4f5f755fff5f4f4f4ffffff44f5f475fffd",
  "45f5ffddfdffffffff45fdfdffffffc5ffff45f4fc45f6fdc5f4fe45fcfdf7f4fc45fcfccffcff55fffd45",
  "f4fcffffff67f7fef5fff5c4fdffccfcfcffffffc4fcf4ffffffe4ffffc5fcf4d5fdf5c5fcfce7feffc6fc",
  "f4ccfcf4fffffff7fff7e6fef6ffffffc4fdf4f5fff544ffffccfffc64fff4f4fff4ffffffcfffff44fff4",
  "44fff44fffff44fff746fff444fff4f4fff455fff544fff4g12/77fff7e7f7ffeffefe67fffe67f6f6ffff",
  "ffe7f6ffeffefe67fff67g17/67fef6g12/67f6f6ffffff67fff675fff5ddfdffdffdfd55fdf55ff5f5fff",
  "ffff5fffff5f5f555fdf5ffffff57f5f55ff5f555f5f577f7f7ffffff5dfdf5ffffff5df5f5f5fffdd5f5f",
  "feffefec5fffce7fffeffffffe7f4ffd5f4fccff4fccdfcfcc5f6fdc7f4fcd5f5fdc5f5fcd5fffde7f6fef",
  "fffffc5f5fc75fff5f5f5ffcdfcfc44f4f444f4f4ffffffc6f5ff44f6fc46fff4ffffff44f4f546f4f444f",
  "4ff67f6f655fff544f4f4ffffff44fff4f5fff744ffffecfffe54fffe66fff6ffffffc4ffff44fff6f4fff",
  "644fff744fff757fff744fff6cfffff55fff755fff7fffffff4fff6f7fff7ccfdffccfffc44f4f455f5f5f",
  "fffffe4f4ff44f4f466f6ff44f4f6e6f6f756f6f454f4f444f5fc75fff544fff4ffffff44f5f47fffff44f",
  "5ffccfcfcffffff44f4f4ffffffc4f5fff4fcf455f5f5g12/46f4f466fff646fff477fff744f6f4ffffff5",
  "4f5f475fffdccffffddfdfdc4fcfc44fcfcffffffe6fefff4fcfc44fcfc44fefcf4fcfd4ffdfc44fcfd6ff",
  "efefffffffcfcfcffffff4ffdffffffff77f7ffeefefe6ef6ff66f6f6g12/66f6fe6ef6f766f6f666f6f7f",
  "7f7f766f6f666f6f67ffff766f6f7g18/c4ffffddfdfdc6f4fcc4f4fcffffffccf4ffffffffc4f5fee6f6f",
  "ee4feffe7f4fcccf4fce4f4fcd5fffdd4f4g14/7ffff55ff5ffcffdfc5ff4f64ffff4ffffffcff5ff4ff4f",
  "64ff4f4fff4f44ff4f54ffff44ff4f45ff5fc5ffff56ff4f4g12/7dffff4df5ffcdfcff4cf4fc44f5fcfff",
  "fffe4f4fff4fefcc4f4fd54fffc5df5fd46fcfc44f5fc66f6fe77ffff44f4fcfffffff5f5ff"]

/-- Packed bitset 15 in the quad geo3r03pos z certificate. -/
noncomputable def certificateQuadGeo3R03PosZMask15 : Nat := sunMask% [
  "77fff764f5ffddfdfd44f5f4g12/c4g10/44f5f455f5f744f5f5ffffff44f5f6g12/44f5f4ffffff66f5f4",
  "75fff5ccfdffccfcfc44f4f44ff4f4ffffffc4f4ff44f4f444f4f46ff6fe44f5f546f4f444f4f44ff4f455",
  "fff566f6feg13/5ffffc4ffffdcfffde4fffcc4fffcffffffc4fffff4fffcf7ffffc4fffcc4fffdf6fffcc",
  "4fffceffffcd5fffdd6fffcffffffc4fffdfdfffdfefffffdfdfdfcfdffecfcfcffffffecfdffeffcfcfcf",
  "cfdecfcfdfffcfdeefcfcfcfcfffffdfdfdfffdecfcffffffffedfffc7ffff74ff5ffcffcfefff4f6g12/c",
  "ff4ff4ff4f64ff4f66ff6f64ff4f7fff4f6ffffff5ff4f65ffff76ff4f6ffffff4ff5f677fff5ccfdffccf",
  "cff44f4f466f6ffffffffc4f4ff66f6f644f4f445f4f444f4f54ff4f4ffffff44fff45ffff544f4f4fffff",
  "f44f5f475fff5ffffffccfdfc44f4f444f4f4fffffff4ffffccfcfc44f4f444f4f444f4fdffffff44f4fcf",
  "fffff55fff544f4f4ffffff55f5f5fdfffdfdfdfffefcfdfcfcfcfcfdfefffffffcfffffcfcfcfcfcfcfcf",
  "ffcfcfcfffefcfcfcfcfcfcfcfdfdfffdfcfcfcfffffffcfffcffffffcdfdffcdfdfe45f5f445f7f4g12/6",
  "7f7f6ffffff45f5f445f7f54ffff445f7f475f5f455fff5ddfdfcg13/5fff5d5f5ffccfcfcc4f6f4c4f6f4",
  "ffffffc4f4ffe6f6f6c5f5f6c4f6f4c6f4f5c6f4f4c4f4f4fff6f4d5ffffc4f4f6ffffffe4fff47ffff544",
  "g10/44f4f644f4f4ffffffc4f4ffcefcfe44f4f444f4f444f4ff46f4f444f4ff44f4fcf5fff554f4f4ffff",
  "ff44f5f4fdfffffcfdfffcfcfffcfffefffcfefffffffcfcfffcfcfefcfcfefcfcfffcfcfffefcfefcfefe",
  "fcfffefdfffffefefffffffffcfffefffff75ff5ffdffcfc5ff4f4g12/dff4ff5ff4f45ff4f47ff4f45ff4",
  "f55ff6f4dffcfcdffcfe5fffff5ff4f4ffffff5ff5f67ffff75ff5ffcffcfe4ff4f6g12/eff6ff4ff4f64f",
  "f4f6fff4feffffff6ff5fe5ff5f74ff4f6ffffffdffcfeffffff6ff7f675fff544f5ffccfcfc44f4f4f4f4",
  "f4ffffffc4f4ff46f5f444f4f444f6f44ff4f54ff4fff5f5f5f4f5f755fff5f4f4f4ffffff44f5f475fffd",
  "45f5ffddfdffffffff45f5fdffffffc5ffff45f4fc45f6fd45f4fe45f4fdf7f4fc45f4fccffcff55fffd45",
  "f4fcffffff67f7fef5fff5c4fdffccfcfcffffffc4fcf4ffffffe4ffffc5fcf4d5fdf5c5fcfce7feffc6fc",
  "f4c4fcf4fffffff7fff7e6fef6ffffffc4fdf4f5fff544ffffccfffc64fff4f4fff4ffffffcfffff44fff4",
  "44fff44fffff44fff746fff444fff4f4fff455fff544fff4g12/77fff767f7ffeffefe67fff667f6f6ffff",
  "ffe7f6ffeffefe67fff677g16/67f6f6g12/67f6f6ffffff67fff675fff5ddfdffdffdfd55f5f55ff5f5ff",
  "fffff5fffff5f5f555f5f5ffffff57f5f55ff5f555f5f577f7f7ffffff55f5f5ffffff55f5f5f5fffdd5f5",
  "ffeffefec5fffce7fffeffffffe7f4ffd5f4fcc7f4fccdfcfcc5f6fdc7f4fcd5f5fdc5f5fcd5fffde7f6fe",
  "ffffffc5f5fc75fff5f5f5ffcdfcfc44f4f444f4f4ffffffc6f5ff44f6f446fff4ffffff44f4f546f4f444",
  "f4ff67f6f655fff544f4f4ffffff44fff4f5fff744ffffecfffe54fff666fff6ffffffc4ffff44fff6f4ff",
  "f644fff744fff757fff744fff6cfffff55fff755fff7fffffff4fff6f7fff7ccfdffccfffc44f4f455f5f5",
  "ffffffe4f4ff44f4f466f6ff44f4f666f6f756f6f454f4f444f5fc75fff544fff4ffffff44f5f47ffff744",
  "f5ffccfcfcffffff44f4f4ffffffc4f5fff4f4f455f5f5g12/46f4f466fff646fff477fff744f6f4ffffff",
  "54f5f475fffdccffffddfdfd44fcfc44fcfcffffffe6fefff4fcfc44fcfc44fefcf4fcfd4ffdfc44fcfd6f",
  "fefefffffff4fcfcffffff4ffdffffffff77f7ffeefefe66f6ff66f6f6g12/66f6f666f6f766f6f666f6f7",
  "f7f7f766f6f666f6f67ffff766f6f7g18/c4ffffddfdfdc6f4fcc4f4fcffffffc4f4ffffffffc4f5fee6f6",
  "fee4f6ffe7f4fcc4f4fce4f4fcd5fffdd4f4g14/7ffff55ff5ffcffdfc5ff4f64ffff4ffffffcff5ff4ff4",
  "f64ff4f4fff4f44ff4f54ffff44ff4f45ff5fc5ffff56ff4f4g12/75ffff45f5ffcdfcff44f4fc44f5fcff",
  "ffffe4f4fff4f6fc44f4fd54fffc55f5fd46f4fc44f5fc66f6fe77ffff44f4fcfffffff5f5ff"]

/-- Packed bitset 16 in the quad geo3r03pos z certificate. -/
noncomputable def certificateQuadGeo3R03PosZMask16 : Nat := sunMask% [
  "7fffff7ffdffdffdfdfffdf6g30/7fffff4ffdf7fffffffffdf6g17/6fffffffffdfdfdfffdffffffddfff",
  "fdfffffdffffcg12/ddfffcg11/edfffffdffffcddfffcdffffdg11/eg13/7ffffe5ffffddfffde5fffeg1",
  "3/5fffff7fffcg12/c5g10/c7fffceffffff5fffdf7fffcffffffddfffffdfffffeg11/cfffffefffcffff",
  "fffcffffeffffeg25/cfffffffffdfdg17/dfffdfffff7ffffffeffffefffff6g30/6ffffe4ffdf7fffdff",
  "ffffff5ffdf7g11/7g12/7ffffdfcfdffdcfcfffcfcfffefefffffffff4feff76fffefffffff7fffe54fcf",
  "75ffcf4ffffff5cfff5fffff7f5fff5ffffffddfdff7ffff7g11/e66fef676fefefffffff6ffffeefffeff",
  "ffffeefefe6efeffffffffe6fefefffffff7fff7feg31/efffcfffefcfffefffffffcg17/efffefffeffff",
  "fefcfcfefcfcfffdg19/dfffdfffffffdfdfffdffff5dfdf7d5fff5g12/77fff7ffffff77ffff55fff7fff",
  "ffdd5fff575fdf5fffffffdfffdg13/7fff7ffffffcdfcffc5fef6g23/6ffffffe7fefeffffffc7fcf6c5f",
  "cf6fffef7f5fffff5fff6fffffffdfffffffff766g10/4ffcf6d4feg14/eefffeffffff66fefe66feff57f",
  "df5e6feff44fcfdf5fff5f4fff4ffffffddfdfffffffffefdfffefcfffffffefffefefffffffefefffefff",
  "efffffffefefffefcfffefcfefefefffeg11/eg33/dfffff7g23/7g17/7fffff5fffffdg30/7ffff7fffdf",
  "fcffcfecffdf6g15/efffffff6fffffffffefeffffff6ffdfeffffff4ffcf7g11/eg12/7ffff5f5ffffccf",
  "fff46fffef4fff4fffffff4ffff46fffcffffffe6ffff5fffff5ffffffdfff5f4fff7f5fff5f4fff4fffff",
  "fddfffdfdfffdfdfdffddfdffffffffddfffdfffffffdffffcdfffcg11/eddfdfffffffccdffffcffdfffd",
  "fffdfdg21/dfcffffdcfcfdfffffffdfeg14/dffffcfffffffffefefffeffdefcfcdcfcg15/efffeg13/df",
  "ff5ecffffeefffceffff7fcfff4g12/ecfff4g12/ecfff7eefff6ecfffffcfff5fdfff5fcg16/7ffff7eff",
  "fffeffefefffffe7ffef6fffffffffeffeffffeg24/effef7g17/6g13/5fff5fdffffdffffd7ffff7g13/5",
  "fffff5fff5g12/57fff75ffff5ffffff77fff7fffffffdfff5ffffffddfffff5fffff5ffffeffffeffffff",
  "f7fffeg12/d5fffeffffffeffffef5ffffc7fffed5ffffc5fffff5fffff7fffeffffffdg114/7fff764fff",
  "fecg11/6g11/4ffff66fff6ffffff66fffffcg16/cffffff5fff7f5fff7fffffffdfffff7fff7ecfdffdcf",
  "fffc4fdfff5fff5fffffff4fffff5fff5g18/d6fefcd4fcf4fffffff5fff5f4fff4g12/7fffff7ffdg14/5",
  "ffef4g17/4g21/cf4effff65ffff5g11/5ffffffdffffffdfffdfffffffdfdfdecfcfefcfefffffffffefe",
  "fffffffcffffffeefefefcfcfffffdfdecfffdeffefffffffffefffdg18/77ffffeffffeeeg22/66fffeff",
  "ffff66fffe77fff7ffffffeeffffe6fff7fffffff6fff7g19/cffffddfffdcefcfeddfffdfffffffcfeg14",
  "/eefefeeefeffffffffdcfcfceffcfdfdfffffcg16/7ffffdffffffcffffdffffffdffffcg17/effffffff",
  "feffffffff5ffff5cffef47g10/dfffff6g12/7fffff6dfdffcdfcg21/4feg14/77fffe5dfdff46fcfcfff",
  "fff66fffff7fffff6fffdfffffffdfdff"]

/-- Packed bitset 17 in the quad geo3r03pos z certificate. -/
noncomputable def certificateQuadGeo3R03PosZMask17 : Nat := sunMask% [
  "g75/dg29/dfdg18/dfffffdg17/ddg16/dg11/ddffffdg35/eg40/cg12/cg154/dg23/7g30/7fffff4ffff",
  "7fffdffffffff7ffff7g63/efffeg17/efffffffeg98/7g28/7g37/dfffffcg11/cg17/eg13/efffdfffff",
  "cg23/dg11/dfdffffffff5dfdf7f5fff5g13/7fff7fffffff7ffff55fff7fffffdffffff75fdf7g42/d5ff",
  "f7g23/6fffffffffefefffffff7fcf6d5fffffffef7f7g17/dg22/7g35/7fffff7fffff7g11/7g38/dg17/",
  "efffffffffefefffefffefffffffefffffefffffefefeg162/dffff7g23/6fffffffffefeffffff6ffffeg",
  "43/5g10/57fffff5fff5fffffff4ffffcffffcfffffff6ffff5g12/dfffff4fff7fffff5g12/ddfffdg24/",
  "ddg11/dfffffffffeg11/edg11/ddg11/dfffdg132/edg17/dfff5g12/ecg17/dfff7eefff7fdfffffcfff",
  "5fffff5g149/7g19/7g17/7fff7fffff7fffffff7fff7g31/7g17/7g17/5fffeg11/ef5ffffc7fffed5fff",
  "fc5fffff5g136/77g17/7g11/5ffffeffffeg13/dg16/effffff5fff7g37/7fdg15/6fffffffffdg18/d6f",
  "effd7fdg56/dffffdg17/4g23/4ffffff5ffffdg18/dg24/dfdfffefeg11/eg15/efefefcfffffffdfdfff",
  "fffeffeg68/e7fffeg12/77fff7g13/7fff7g31/dg10/dffdg15/cfeg15/efefeeeg10/ddfdffeffcfdfdg",
  "69/efffffffffeg20/7g35/6g30/6feg15/7fffeffffff66fffeffffff66g28/"]

/-- Packed bitset 18 in the quad geo3r03pos z certificate. -/
noncomputable def certificateQuadGeo3R03PosZMask18 : Nat := sunMask% [
  "g60/eg44/dfdfdfffdg12/dfffffdffffcg29/effffffdffffcfdfffcdffffdg71/dg12/cg16/eeg30/dg3",
  "5/cg47/dg17/dfffffffff7g17/7g30/7fffff7ffff7g12/5ffff7g29/dfffdfffcfdfffffffffefefffff",
  "ffffcfeg21/dfdfffffcg19/7g23/7g117/efffdfffffeg11/dg17/efffffffefffffefffcfffffcg23/dg",
  "11/dg10/7dfff7fffff5g12/7g17/7dfff7fffffdffffff7dfff5g29/7fffffffffefffffff7g30/effefe",
  "g11/6fffef6fffff7g78/7fffff7fffff7g11/7g38/dfffffdg47/dfffffdg146/7ffff7fffdfffffcffdf",
  "fdf7g23/7fffffffffeg11/dffffffff5ffdf7g29/dfdfffffdffffdffffffefffcfffffffcg16/eeffffd",
  "g12/dg11/dfffdg13/dfffdfffffdfffffffffdffffffffdg35/dffdfffffffcg43/dfffffdfdfdfffffff",
  "dfeg19/dfffffffffefeffffffdffcfffdfcg37/deffffffefffefffff7fefff4g30/eefff7eefff7fefff",
  "ffefffffffff5g131/5fdfffffffffd7ffff7g13/dfffffdfffdg12/5ffff75ffff5ffffff7ffff7g41/eg",
  "11/eg29/effffffcffffeffffffcg142/7fffffffdg23/dffff7ffff7g13/dg16/effffffdfff7g23/7fff",
  "ffffdffffddfdg15/dfffffdfff5g23/dfdfdg13/7g24/7ffdg14/dffefcg17/5g21/cf4g37/dg17/dfdff",
  "fcfeg11/eg14/eefefefefdfffffdfdfcffffeffeg43/eg24/7g17/7g12/efffffefff7g31/dfffffdffff",
  "dffdg15/cfeg14/eefefeeefefffffffffcfcfeeffcfffdg27/dg18/dffffcg27/effffffffdffff5fffef",
  "6g30/7fffff6ffffffffeg21/efeg14/7g11/6eg10/7g29/"]

/-- Packed bitset 19 in the quad geo3r03pos z certificate. -/
noncomputable def certificateQuadGeo3R03PosZMask19 : Nat := sunMask% [
  "7ffff7fef7ffffffff7ff7f7g30/7ffff7eef7f7fffffffffdf7g13/eg10/7ff5fdfdffffedffffcfffffd",
  "fffffcffffeg29/efdffffcffffefdffffcg41/dg41/effffecg16/eeg16/eg13/dfffdfefffffffdfdfff",
  "dfffdfdfdfffffffcfffffffdfdg15/cg17/dfdfdfffffcg11/dfffffffff7g15/df7g18/7g11/7ffff7ff",
  "fff7fffdg11/df7g18/7ffdf7fffffdfdfffffdfeg11/7fffffffffdf6fffff7g15/dfffffff6f6g11/7ff",
  "fff5g23/7g15/7f7fffff7g79/dfffdfdfffffffefffffffdfffffeg17/dfffffffefffefffefffffefffe",
  "fefffcfefdfffffffcfffefffffffdfffdfffffffdfffffdfffe7ffff7effff4g12/7g16/6edfffffffffe",
  "ffffff7dfff5fdfffdfffffeg17/dfffdffcffcfcffffffeffefeg24/effefedffdfffffdfffffcfcg17/e",
  "g11/dg117/dg17/dg35/dfffffdg146/7ffff77ff5fffffeff7ff5f7g21/5f7fffffffff6g11/5ffffffff",
  "5ff4f7g137/deffdffdffdffffffffcg20/dfdg12/dffcfffffcfeg37/dfffdecffffccfcfcfffffffdfcf",
  "4g13/dfff5ffffffeffefefffeffcefcfffcfcf6g13/efff6fffffffdfdf5fffffd6g10/dfffff5fffff4g",
  "17/5g12/effff7fffff7fffff5g11/5fffffeg24/effefeffffff6ff6g11/eg14/7g20/ef6g17/6g11/77f",
  "fff7fdfdffdffdfffffff7g13/dfffffdf5g14/dff5f7dffdf7fdfdf77ff7f7fffffffdfff7fffffffdfdg",
  "11/5ffeffefeg11/eg24/effefecff6ffcffcfefff5ffcff5g13/efffffffff5g115/7ffffffedg10/6fff",
  "f6fffffffdffff7dfff7g11/7edffffdffff7fffff6cffffffdfff7fdfff7g11/7fffff7ecfdffceffffdf",
  "ffff5df5f7fffffffcffff7dfff7fffffffffefefffffffefff6fcf4ff4cfffffffff7g12/7dfdf7ffffff",
  "6cfdg14/cdfcfcfffffffcfffffdfdf5g18/cffff6fefff6g13/eg17/dg11/dfdfdfffdfdg13/efefffdfd",
  "ffffffffeefefefcfcfffffdfffcffffeffefffffffffeg33/eg11/eg25/efffeg13/efffffeg11/eg22/e",
  "cffffddfdffdff5g15/cf6g14/eefefeeefefffffffffcf4feeffcfffdfffffcg21/dfffffffffdffdffdf",
  "7cffff4g15/dg11/ef7dffdffdffff7fffcf4g17/6g18/6ff5ffcdfcg21/cf6g14/7fffffddfdffeefcfef",
  "fffff6ef6fffffffffeg16/"]

/-- Packed bitset 20 in the quad geo3r03pos z certificate. -/
noncomputable def certificateQuadGeo3R03PosZMask20 : Nat := sunMask% [
  "g60/eeg52/edg10/dfffffdffffeg29/effffffcffffefdffffcg83/effffeeg16/eeg30/dfffdg19/dg11",
  "/cg47/dg27/7g17/7g30/7ffff7fffff7g17/7g18/7g10/dfffffffdg31/7g23/7g19/7g23/7g117/eg39/",
  "efffffffefffffefffefefffeg35/dg10/7ffff7fffffcg12/7g16/6eg17/7ffff5g33/dfffffcfeffffff",
  "fffefeg24/effefefffffffffdfffffefcg29/dg177/dg146/7ffff77ff5fffffefffff5f7g21/5f7fffff",
  "ffff6g11/5ffffffff5ff5f7g137/dfffffffffdg31/dg21/dfeg41/dg53/effffffdg46/deg16/7fffffc",
  "g30/effff7fffff7g17/5g33/eg11/eg11/eg14/7g20/eg37/7fffffffffdfffffff7g13/dfffffdf5g17/",
  "7f7dffdf7fdfdff7ff7f7g19/dfdg19/eg11/eg29/eg11/effffffcg142/7fffffffdg15/eg12/7ffff7g1",
  "1/7eg16/6cffffffdg21/7g47/7g41/7g24/6dg16/ddfefffffffffcfffffdfdf5g23/6fefff6g45/dffff",
  "fdg15/efefffffdffffffffeefefefefffffffdfffeffffeffeg43/eg11/eg43/efffffeg35/dfffffdfdg",
  "21/ef7g14/eefefeeefefffffffffcf4fefffcfffdg27/dg17/7dffffcg27/ef7ffffffdffff7fffef4g36",
  "/6ff7fffffeg21/ef6g14/7g11/eefeffffffff7ff7g26/"]

/-- Packed bitset 21 in the quad geo3r03pos z certificate. -/
noncomputable def certificateQuadGeo3R03PosZMask21 : Nat := sunMask% [
  "7ffff7fef7g11/7f7g30/7ffff7fef7f7g48/efffffeg11/effffeg29/eg18/eg41/dg41/effffeg18/eg3",
  "0/dfffdfeg29/efffffffdfdg15/eg17/dfffdg27/7g17/7g18/7g16/7fffff7g17/7g18/7g10/dfffffff",
  "dg31/7g43/5g23/7g117/eg39/efffffffefffffffffefefffeg41/dfffefffff7fffffeg29/6g23/7g33/",
  "dfffffcfcffffffeffefeg27/efeg15/cfcg29/dg135/dg188/7fffff7ff5fffffeg29/dg11/6g20/7ffcg",
  "139/dfffdffdffdg97/defffffcffffcg11/eg24/effffeffffffcg40/dfffffdg11/dfffff5fffffeg17/",
  "5g17/7g11/5g11/dg42/effeg11/eg14/7g20/eg44/dffdg27/df7g17/7ffdffffffdfdg27/dfdg11/7ffe",
  "ffefeg11/eg24/effefefff7g11/7ffdg142/7fffffffdg10/effffeg12/7dfff7g11/7ffffffdg10/6cff",
  "ffffdg27/7g36/7ffff7g27/7ff7g35/6eg16/cdfefffffffffefffffdfdf5g18/cffffffefff6g31/dg11",
  "/dfdfdfffffdg19/dfdffffffffeefefefeg11/cffffeg46/eg55/efffffeg34/eeffffddfdg21/ef7g14/",
  "eefffefefefffffffffcf4fefffcfffdg27/dg12/dfffffcffffeg15/dg11/eg17/cfcg36/6ff5ffcdfeg2",
  "1/efeg14/7g11/eeg40/"]

/-- Packed bitset 22 in the quad geo3r03pos z certificate. -/
noncomputable def certificateQuadGeo3R03PosZMask22 : Nat := sunMask% [
  "7666f644445f444cfcf444f6544656fffffff4545cffffffc6545566f6f6e67676464454ffffff45c4f5ff",
  "dcfdffffff76767e444454fddfddcccfdfcccfffcccffcdccfdeffffffffeffeecefdcffdfddeeeffefeef",
  "feceffdcdccfdccfcffdfeg10/dcdfdccccfdcff4c544f4c5f4f6cfc4f4cf4g14/4c7effcf544f4c546f6f",
  "7fef6e775f5f55cf6c546f6ef7ff6e7fffffff5f5c7c6f6f7ff4645466fe7f4fecff5575f5g13/4645c44e",
  "455666456667677f76676g12/4465f7f4657fffffffdcfcdc446454fdddddg31/dddddffffffdfddddg12/",
  "dfddddffffffddddfdfdddddffffffddfdddddddddffccdcff445ff44cfcf444f4f4465ffffffff4447cf4",
  "c554f64454f66f76f66e76f64454fccffcfdfdfdf44457fffffff4f45cffffff7fe676ffffffffeefeffff",
  "fff7ee7efffffff7ef7e67e6f667e676effefee7e6776ff676e7e6f667eff7f7e67fffffff77f67e67ef76",
  "744fdf444f5f444eff4447ff54465ffffffff6475f44c65f46465f666e7fef667f46465fcc465f44fffff4",
  "4e5fffffff5457df55575ff66676f4445fffffff64c4f4f44656fffffff5445c64cc76664454f66676e666",
  "76f6465cf555556444f5f4fc77ffffff74565cecccdc766676644c5f445cfc44f4f4544656g13/6e6f6cf4",
  "454766676f7777ff64454c466545454f5f4c475ffffff56545ccccfdc776e7fffffff6e6ffe666efeff7e7",
  "efffffff77f7f66ee7e666f7f666f7ee66e7e76feffe66e7e666efff6fe7fffffff767e7e666e7ffedffcf",
  "fffffdeccfccecffcdfcefffffffffeccfcffffffceccfdfefefeeeeefececcfcfeccffffddfdfeccfffff",
  "fffdfddffceccfcg108/74445544445ff44cfc4444f4544656g12/44cf54c64654f66676e7677646f554g1",
  "3/44455ffffff5454dc6666767c44f44c44df555fff6444fc5646d6fffffff444fd4fc4df4644dfe666f6e",
  "f66f6fffffff557d5f444f5f444d5ffffff5f54dcccefdcfccdddcccfdfcecdfccefdffdccffefffffffcd",
  "ddccccddcffffffefeffefeeffedecddccccddfcccffdfccdddffffffdcdddceefffefdcedccdcfdfcdccf",
  "ccdcefcddfefeg12/efccdccfccdcefeefeffffffcfccdccdfcdfcdccfdfdccg11/efeffffff7666767464",
  "5ff66efe6444f5744656ffffffff445c64c45f6645546666f6e66776664454e464d56444f5fcc655ffffff",
  "76545cecccdcfffcfccf64ff4f6cfc4f65fc7f66feffffffff64fc4ff4f4ff76f47ff7f7ef66f6fffff6cf",
  "6cf45ff5f5g12/df7cfc5f7ff574445cf4445f555dff564cfcg13/cc4fc44c45c46645cffffffe6e67e4e4",
  "c5dc4445e6676fff44c5dffffffdf545c44445cf44454c4445fcdcefcc644fff67676fffffffc4f5dc4c45",
  "4e66676f6667ef77777c64cf4c44554c444f7f5d555ffffffd4545cd55557g108/744474ffffff444eff54",
  "f4fc564676fffffff4447c44c4744644ff777777e6667e4646ffd44474c644f5f45475ffffff54547cffff",
  "fff5f454ddfddfd4fffcc4f4f4g13/4f75fc4ff55c6f454e6fe76ffffffc6f45cc4f4d4c4f4f5f6f677fff",
  "fffd4f45fccf454744c5444fc7fffffff446cfcdccedefffffff44c5c44ec54464e547f7f77f77f77475c5",
  "4e44f54fffffff44e5g13/66ef7ffcccdcecccdfefccfcecccfcfccefffffffffcccdefcccdcffffffeeee",
  "feeeeffeeeccdcecffdfefccfdg13/dddfdffffff77ee7fffffff66fefeeeeeff7666f6fffffff6667e66e",
  "f7677777fffffffe67f777f667feeeefe66f6f7ff6677ffffff7676ff666676f6c4f644c45f55fdffceccf",
  "eg13/cc45e54c45646d45666e6f6e6e676ffffffc4c45645c4f7fcfcdfffffff74d45e55d5577c4c5cffff",
  "ffdd5fff4f4ffc5c465efffffffc455e6ce45c4e445c6e667eee677f5f555ddc445c5d55fdfc445dffffff",
  "5c545cffffff76767666767feefefef676f6767676fffffff676feffffff667677667676ffffff66f67fef",
  "76767777f7f67777g12/667e76"]

/-- Packed bitset 23 in the quad geo3r03pos z certificate. -/
noncomputable def certificateQuadGeo3R03PosZMask23 : Nat := sunMask% [
  "7666f644445f444cfcf444f4544656fffffff4545cffffff46545566f676e67676464454ffffff4544f5ff",
  "dcfdffffff76767e444454fddfddcccfdfcccfffcccffcdccfdeffffffffeffecccfdcdfdfddeeeffefeef",
  "feceffdcdccfdccfcffdfeg10/dcdfdccccfdcff4c544f4c5f4f4cfc4f4cf4g14/4c5cffcf544f4c546f6f",
  "7fef6e775f5d55cf4c546f6ef7ff6e77ffffff5f5c5c6f6f7ff4645466f67f4f6cff5575f5g13/4645c44e",
  "455466454667677f76676g12/4465f5f4655fffffffdcfcdc446454fdddddg31/dddddffffffdfddddg12/",
  "dfddddffffffddddfdfdddddffffffddddddddddddffccdcff445ff44cfcf444f4f4465ffffffff4445cf4",
  "c554f64454f66f76f66676f64454fccffcfdfdfdf44455fffffff4f45cffffff7fe676ffffffefeefeffff",
  "fff7e676fffffff7ef7e67e67667e676effefee7e6776ff676e7e6f667e7f7f7e677ffffff77f67e67ef76",
  "74475f444f5f444eff4447ff54465ffffffff4475f44c65f46465f66667fef667f46465fc4465f44fffff4",
  "465fffffff54575f55575f766676f4445fffffff6444f4744656fffffff5445c64c454664454f66676e666",
  "76f64454f555556444f5f4f455ffffff74545cecccdc76667644445f445cfc44f4f4544656g13/6e6f64f4",
  "454766676f77777f64454c444545454f5f44455ffffff54545ccccfdc776e7fffffff666ffe666efe7f7e7",
  "efffffff77f7f66ee7e666f7f666f7ee66e7e76fe7fe66e7e666efff6fe7fffffff767e7e666e7ffedffcf",
  "fffffdeccfccecffcdfcefffffffffeccfcffffffceccfdfefefeeeeefececcfcfeccffffddfdfeccfffff",
  "fffdfddffceccfcg108/74445544445ff44cfc4444f4544656g12/44cf54464454f66676e7677646f554g1",
  "3/44455ffffff54545c6666767444d44444df555fff4444f45446d6fffffff444dd4fc4df4644df6666f6e",
  "f66f6fffffff555d5f444f5f444d5ffffff5f54dccccfdcfccdddcccfdfcccdfcccfdffdccfdefffffffcd",
  "ddccccddcffffffefeffefeeffedecddccccddfcccffdfccdddffffffdcdddceefffefdccdccdcfdfcdccf",
  "ccdccfcddfefeg12/cfccdccfccdcefeefeffffffcfccdccdfcdfcdccfdfdccddfffffffffefeffffff766",
  "67664445ff66efe6444f5744656ffffffff445c64c45f664554666676e66776664454e444556444f5f4445",
  "5ffffff74545cecccdcfffcfc4f64ff4f6cfc4f65f45f66f6ffffffff64fc4ff4f4ff74f47ff7f7ef66f6f",
  "ffff6cf64f45ff5f5g12/5f74fc5f7ff574445cf4445f555dff5444fcg13/444fc44c45c46445cffffffe6",
  "667e46445dc4445c6676fff4445dffffff5f545c44445cf44454c4445fcdccfcc444fff67676fffffff44f",
  "5dc4c454e66676f66676f77777c644f4c44554c444f5f55555ffffffd4545cd55555g108/744474ffffff4",
  "44cff54f4f4544676fffffff4447c44c4744644ff777777e666764644ffd444744444f5f45475ffffff545",
  "47cfffffff5f454ddfddfd4fffcc4f4f4g13/4f55fc4ff55c6f454e6f676ffffffc6f454c4f454c4f4f5f6",
  "f677ffffffd4f45fc4f454744c5444fc5fffffff444cf4dccedefffffff44c5c44cc54464c547f7f77f77f",
  "77475c54c44f54fffffff44c5g13/666f7ffcccdcecccdfefccfcecccfcfccefffffffffcccdcfcccdcfff",
  "fffeeeefeeeeffeeeccdcecffdfefccfdg13/dddfdffffff77667fffffff66fefeeeeeff766676fffffff6",
  "667e66ef76777777ffffffe67f777f667feeeefe66f6f7ff6677ffffff7676ff666676f4c4f644c45f55fd",
  "ffccccfeg13/4c45e54c45646d45666e676e6e676ffffffc4c45645c4f7fcfcdfffffff54d45e55d5577c4",
  "45cffffff5d5fff4f4ffc5c465efffffffc455c4cc45c4e445c6e667eee677f5f555ddc445c5d55fdfc445",
  "dffffff5c545cffffff76767666767feefefef676f6767676fffffff676feffffff667677667676ffffff6",
  "6f67fef76767777f7f67777g12/667676"]

/-- Packed bitset 24 in the quad geo3r03pos z certificate. -/
noncomputable def certificateQuadGeo3R03PosZMask24 : Nat := sunMask% [
  "fffefeffffffecccfdfcccfeg13/ddfddffffffdffdddeefefeg42/ececfcfddfdfcfcfffedcfffcfdfffd",
  "fdg11/efffedffffffffdg13/cfffdfddffffcfcg21/cdffffffdc54dfccff7ffcfd7fccfcg14/ce7fffcf",
  "74dffd5g19/dffc747feef7ffff7g13/7fff7ffffefefffeffeffeg21/efefeeefeffeefeg51/efffefdfd",
  "fdg31/ddfddffffffdffdddg12/dfdddfffffffddddfdg26/ecdcff64ffff6dfcfcecg15/c667cf6e776f7",
  "f55df7ff7effffffff645g39/e6f6ffffffffeffeffffffffeffeffffffffef7fffe6f6fff676fffefeg11",
  "/6fffef6fffff7fff77g15/eff6ffffffefffffefcefffccfffdcdefffffffffecfdffffffffeffdfeeg10",
  "/ceceffccffffccfffffddfdg13/ddg12/55ffffffff7df5f5f557f7g12/77ff77fffffff7ff77fffffff7",
  "575dffffff7555f5g25/7f6f6ef4cffe67efec4f4f6f666feg14/eff6cff4f6f6f6f6fffffff644d6e4f6d",
  "6d456f7f7ddg14/ccefff776effffffff6e6fff666efeff7eg12/7feeeefeffff7f67fffeffffff77ffffe",
  "6fe7e666efff7ff7g13/666e7fffdffdfffffffffdffffdffdffdg11/dffdfffffffffdfdg14/dffdfffff",
  "ffffdfdfffdg128/7544555ff5fff44cfc5444f4g19/4cf74f6f67ff7f676ffffff56f55cg13/55555g13/",
  "76ef67d4ff44f4fff755fff664ffc774ff6fffffff44ffd6fcfff4effffe6fffeg13/5ffd5f44ff5fffff5",
  "g12/ccefdcfdfdddffcfffeecdfcffffffdcfffefffffffcffdcfeeffeffffffeffffeffffffdecfdcccff",
  "dffffffffdfdfdg12/eefffefdcfdfdfcffffdccfdddcffcddfeg16/ecfcdffedcfffefeffffffdfcddcdd",
  "fcdfffeeffffddg20/7766f6fff6fff66efeeccefd744ffeffffffff475c6cc67f7ff755g12/eecefee4f6",
  "df644ef5ffd755g12/eeeefffffdfccf64ff6ffcfcff6ffc7f66feffffffff66fccffcfcfff6f4g17/7cff",
  "cg26/5ffff57766feff66ff7f7fff766eg16/e6fef6e6fe66f6feg12/6eeeffffffff6676g20/6ffefff5f",
  "f57dfffffeffffefffffff6fff6fffffffeff5ff4ff76e6ff76fefffeffffffc6ffffd4ffffc4fff7f5ff5",
  "7g12/d5ff57g109/7f574ffffffe54fffffffffd767f6fffffff5477c45c5766ff5g14/4747ffffffffeff",
  "5f5f55575g19/7f676fffffff6fffec6f4g15/7f75fd7ff75e7f67g13/c6f65cd6fcd4fffffff7f777g18/",
  "7dcc5ccffcffffffff6eeefedcfefefffffffccf5f4cec74fffff7g14/dc54g16/7g13/6eff7ffdddfdg12",
  "/ecccfcfccefffffffffecefeg12/eefefeg13/dffffefeeg38/6ffffeefffff777ff7fffffff7fffe67ff",
  "f67g19/7fffeffffef7fff7ff7ff7g12/677ff6fff7ff6fcfff75ffffceccfeg13/cc6fe54c47e66f67e66",
  "f6feg13/ef67e4fcffffdfddg19/7f5e7cffffffffdfffffffff5f5efeffffffffdfde6ff67e4ff65cfffe",
  "g17/6fe7f77ffff575g19/7f777e6f76ffeefefefff6fe767efefffffff6f6feffffffe6ff7f67ff7effff",
  "ff66ffffffff7f7777fff7777g13/667e7e"]

/-- Packed bitset 25 in the quad geo3r03pos z certificate. -/
noncomputable def certificateQuadGeo3R03PosZMask25 : Nat := sunMask% [
  "g21/dg15/dg13/dfdg48/ecfdfefdg10/efffffdfffffdg41/cfffffdfffffcg101/dffffcg67/eg11/eg5",
  "3/efffeg48/dg29/dg46/eg19/ef6fffff7fffff7g17/6g43/7g71/7fffffffff7g19/7g15/efffdfffffc",
  "feg21/efffffeg11/efefffcfffffcg37/dffffffff7dfdf7fffff7g12/7g16/7g11/dffffff7dfdg32/ef",
  "ffffeffeffddfffffffefeg18/cffdfefffefefffffffffdfeeffefeg24/edg63/eg15/efffefeg21/eg55",
  "/dg35/dg128/7ffff7fff5fffffcff5ff5f7g27/6fffff6ffffffff5ff7feg41/deg22/efffffffeg10/ce",
  "ffffeeg21/dg11/dg12/effffcg59/eg11/eg35/efdg11/dfdffffffffddfeg19/ddffffdfffefeffffffd",
  "ffdfdddfcg32/7ffff7fffffffefffefffffffefffeg12/7fffff7ffff5g12/eefffffefffffefffffffff",
  "5g27/7ffeffeffffffff7ff6g11/6g11/7g20/effeg26/7fffff7g17/7g20/7fffff7ff7g17/7g11/7ff7g",
  "20/7g17/effffefffffffeg11/efffffdffffeefffffefffeffffffcefffffdffffccfffffdg17/dg117/7",
  "fffffffdg10/dffff6fffffffdffff7dfff7g37/dfff7g31/eg33/7eff6g15/efffefefff6fffffffff7f7",
  "g24/effdffffffff7fffffdcfefefffffffcfffffdfdf5g21/cf4g30/eefffffdg19/dfffcg11/efeg14/e",
  "efefeg13/dffffeffeg38/effffeffffff7ffff7g12/7fffff7g23/eg16/7g12/6ffff6ffffffeffffffdg",
  "25/7g14/eefffeg13/ef6feeffffffdfdg25/dg18/dffffeg21/efcfffeg17/efeg30/7fffff6ff7ffeefe",
  "g21/ef6ffffffffeeffff7g11/6eg10/7ff7fffff7g20/"]

/-- Packed bitset 26 in the quad geo3r03pos z certificate. -/
noncomputable def certificateQuadGeo3R03PosZMask26 : Nat := sunMask% [
  "7f77f76e677ffffffffe67f6g14/777fffffffeef7776ef7f6ef7777g36/6f67f6fddfddedefdfcfefffcf",
  "cfffdfdffeg22/ddffeffeffefffdffffcdffffccffffdg27/d75ffddffdffcff6fcefcg14/ee7fffff77d",
  "ffd55efffffefef7fdfdff5effe76ffffffffee7g20/dfdddfeg29/cfffcfffdfdfefeg11/eg15/efdfffc",
  "fdg19/efddffdg31/ddffdffffffdffffdg12/dfdffdffffffdfdffdfdffddg16/ddffffddff67dfffeffe",
  "fffffffe77g17/7f7fef7fefe6fffff7ffffe47f4fcfffeffffffff67f7g21/777g58/7g22/77g17/7ffdd",
  "ffffdffdffffeffffdffffcfeg10/cfdfffdffffeffdffeeg10/eeefffcfedffcg24/dfffff7ff7fd4dfff",
  "fffff6fcff4ff4ff6fffffffdcdfc7fff7f7fffffffef76efff77ff4ffcffffff6f4df5ffff77g24/edecd",
  "fcdfcfecffefcffeefeg18/cffcfcffeefeffffffffddfdcffedcfffffffdccfdg12/edcfdcg110/dffdff",
  "ffffdeeeffcfcffcffcefffffffffefcfcffffffcffcfdfefeffeefeffeeccfcfffffffffdfdfeeeg128/7",
  "ff7777f655fffeeff5f46f65f5ff7g14/df7fdff65fff667fffffffdff5f7g15/45g15/eg119/effffffff",
  "eg23/eg17/effefffffeffeg37/ddfdfeddfffcdfdfeffffffddfefeg14/dfffdffdddeffefeffffffcfdd",
  "ffcdfcdfddddfdg24/7ffff7feffdg13/7efff6g10/5cffff7f7fff55fefff6eeff7ffffff5feffd5fefff",
  "fffff55g26/eeg10/efff7fe6g23/7ff7ff7g14/effeg26/7fffff7f77fffc44ffdffdff5e6g16/cc4fffd",
  "d5ff4ff4g11/7ffdf5dffddfdff6ef6fffcfcg14/6d45g11/75feffefeg11/7g10/5ffdffffeff677fffef",
  "efff777fffefefdf7f7cdffffffff7g14/dff57g110/55f7fffffffdefffffffff7ff7f6fffffffff77e7d",
  "f577ffffff7f7777efffffdf57fffff7f6df65f7fdd577g31/effffeefefeg13/eff7ffffff7eff677g13/",
  "efffeeef6f6eef7f7fef77g13/efff7eff7ff76cg10/6e7efedcdefffffffffc5ffffdfdf5fffff57f7ff7",
  "ff7ff7cf5ff4eefff6fffffffe5eg21/ddddg10/dffeffefcg13/cccfefdddfdffffffeeeefefeefffffdd",
  "fdecffdfefeeg43/efeffffff7ff6g17/7g14/7fffff7ffffefffffffff7fffff7g14/7ff6ffffffeccedf",
  "ddfdg22/c5feg12/eeeffeeeee7fffffffdcf4deefccfffcfcdg14/dd75fff5d5dffffffdfffffcf7ffddf",
  "7ffeffffffff5d7efffd7ffffc5cff7e7fef7f7g10/efeff7fffff7e7g19/7f7f7f6f767feefeffff76g15",
  "/efeg14/7f7f7fffffffeef6ffffff7f7f77fffe777g19/"]

/-- Packed bitset 27 in the quad geo3r03pos z certificate. -/
noncomputable def certificateQuadGeo3R03PosZMask27 : Nat := sunMask% [
  "g48/eeg52/effffeffffffedffffefffffdfffffdffffeg23/dfffffeffffffdffffcdffffccg52/dg24/d",
  "ffffdg18/effffeg31/dfffdg31/efffffffdfdfefeg11/eg17/dfffdfdg19/eg48/dg29/dg34/dg11/eff",
  "fffffef7g17/7fffff7g17/7g43/7g81/7g35/efffffffffcfeg21/efffffeg11/efefffefefffcg35/dg1",
  "0/7ffff7fffff7g12/7g16/7fffff7fffffdffffff7g35/effdffeffcfedffffdfffefeg18/cffdfefffef",
  "efffffffffdfdeffefcg11/dg12/effffcg121/efeg11/efffffffffefeg11/cfffefefffefefffefcfeff",
  "fffffffdg134/7ffff77ff5ffffffff5ff7f7g27/6fffff6g11/7g17/5g199/eg37/dfffffdg17/dfeg20/",
  "dffffdfffefeffffffdffdffddfcg56/7efffeg23/5fffffffeg11/efffffefffffffff5g42/7ff6g23/7g",
  "20/effeg32/7g14/dff5g18/df7fffdf5ff5ffdg11/7ffdffdffddfdff7ff7g20/7df5g14/effffeg30/eg",
  "10/eg11/effffffcg142/7fffffffdg10/7ffff6g12/7dfff7g11/7ffffffdg11/dffffffdfff7g31/eg23",
  "/efffffffff7eff6g15/efffefef6f6eef7fffff7g26/6dg16/dcfefffffffffcfffffdfdf5fffff7g17/4",
  "eefffeg31/dg21/dg19/dfdffffffffeefefefefffffffdfdecffffeffeg43/eg11/6g43/eg15/7g24/edf",
  "ffffdfdg23/7g14/eefffefefefffffffffef6feeffcfffdfdg25/dg12/dffffddffffeg21/efcfffeg17/",
  "efeg30/7fffff6ff7ffeefeg21/efeg14/7g11/eeg10/7ff7fffff7g20/"]

/-- Packed bitset 28 in the quad geo3r03pos z certificate. -/
noncomputable def certificateQuadGeo3R03PosZMask28 : Nat := sunMask% [
  "7fffff6ef7g11/7f7g24/eef7f77ffff7fff7f7g49/dg21/eg29/eg57/dffdffcfffffffdg15/effffffff",
  "dffdffeg11/dg42/dfffdfeg37/dfdg15/eg21/dfdg25/dg42/dg17/dg11/dffffdfffffdg17/dfffffdff",
  "f7fffffffeg27/7fffef7fefeg31/7g107/7g27/dfffffffefffffffffdg29/eg17/efefffcg46/7ffff7f",
  "ffffeg12/7g16/6g18/7ffff7g33/dffcffcfefffffffffefeg18/dffffffffefeg12/cffefcfffffffffd",
  "fdg17/dg135/eg11/eg11/dfffefefffffeg158/7ff5ffffffff7ffff7g27/6fffff6g29/5g237/dffffef",
  "ffffcg12/dfffeg18/dffdffeffefeffffffcfffffddfcg61/eg47/5g11/dg27/eg44/7g17/effeg32/7ff",
  "ffffefeffdffdff5g24/df5ff5ffcg11/7ffdfffffdffdff6efeg23/dg11/7ffeffeg32/eff6g11/7g11/7",
  "g145/7fffffffdg29/dfff7g11/7ffffffdg10/7dffffffdg35/eg33/7fff7f7g13/effffeef6ffeefffff",
  "ff7g26/6cg17/dfeg17/df5fffff7fffff7fffff7cfffffeefff6g31/dg13/dfffffffdg19/dfdffffffff",
  "eefefefeg10/ecffffeg46/eg55/eg40/ecfeffddfdg38/eefffefefeffffffffdcf4fefffefffdfdg25/d",
  "g12/dffffddffffeg15/dfffffcfefffeg17/efeg30/7g11/eefeg23/eg14/7g11/eeg19/7g20/"]

/-- Packed bitset 29 in the quad geo3r03pos z certificate. -/
noncomputable def certificateQuadGeo3R03PosZMask29 : Nat := sunMask% [
  "ffffffeff7g11/7f7g27/7f7fef7f6fff7f7g36/effffeg29/eg29/eg17/eg53/dg15/effffffffdg100/c",
  "fffffdfefeg11/eg15/efffffcg21/eg41/dffffffdg17/dg11/dg38/7fffffffeg27/7fffff7fefeg11/e",
  "f7fffefffefffffffff7g107/7g45/dfeg21/eg23/efffffcg46/eg10/7g11/dg17/7fffff7g12/eg272/e",
  "g11/efeffffffdg17/eg18/eg139/7g14/dffff7g21/7fffff6ffffffffdff7g17/6g145/eg107/effffff",
  "dffffeg18/dffffffffefeffffffdg70/eg11/cg13/efff6feg15/7g156/dg20/efffdf7ffdff6g11/7ffd",
  "g11/eef6fffcfeg17/7g11/7ffeffeg13/7g18/eff7g11/7f7g11/7g151/dg15/6g11/efdfff7g11/7ffff",
  "ffdg10/efffffffdg35/effffeefeg25/7fff7g15/effffeef7f6eef7fffef7g26/eg11/eefefffffeg19/",
  "5fffff7fffff7fffff7dfffffeefffefffffffefeg145/efefffffffff7g43/eg33/6g13/dg41/eg17/ef7",
  "fffffffffdfeg15/df7g20/dfffffdffffeg11/efffffffffefefffeg19/efffffffffeg32/eefeg23/eg2",
  "6/eef6g38/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R03PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R03PosZMask1
private noncomputable def m2 : Nat := (sunMask% ["g3240/"])
private noncomputable def m3 : Nat := (sunMask% ["g3240/"])
private noncomputable def m4 : Nat := certificateQuadGeo3R03PosZMask2
private noncomputable def m4c0 : Nat := certificateQuadGeo3R03PosZMask3
private noncomputable def m5 : Nat := certificateQuadGeo3R03PosZMask4
private noncomputable def m6 : Nat := certificateQuadGeo3R03PosZMask5
private noncomputable def m7 : Nat := certificateQuadGeo3R03PosZMask6
private noncomputable def m8 : Nat := certificateQuadGeo3R03PosZMask7
private noncomputable def m9 : Nat := certificateQuadGeo3R03PosZMask8
private noncomputable def m9c0 : Nat := certificateQuadGeo3R03PosZMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R03PosZMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R03PosZMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R03PosZMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R03PosZMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R03PosZMask14
private noncomputable def m14c0 : Nat := certificateQuadGeo3R03PosZMask15
private noncomputable def m15 : Nat := (sunMask% ["g3240/"])
private noncomputable def m16 : Nat := (sunMask% ["g3240/"])
private noncomputable def m17 : Nat := certificateQuadGeo3R03PosZMask16
private noncomputable def m18 : Nat := (sunMask% ["g3240/"])
private noncomputable def m19 : Nat := (sunMask% ["g3240/"])
private noncomputable def m20 : Nat := certificateQuadGeo3R03PosZMask17
private noncomputable def m21 : Nat := certificateQuadGeo3R03PosZMask18
private noncomputable def m22 : Nat := certificateQuadGeo3R03PosZMask19
private noncomputable def m23 : Nat := (sunMask% ["g3240/"])
private noncomputable def m24 : Nat := (sunMask% ["g3240/"])
private noncomputable def m25 : Nat := certificateQuadGeo3R03PosZMask20
private noncomputable def m26 : Nat := certificateQuadGeo3R03PosZMask21
private noncomputable def m27 : Nat := (sunMask% ["g3240/"])
private noncomputable def m28 : Nat := certificateQuadGeo3R03PosZMask22
private noncomputable def m28c0 : Nat := certificateQuadGeo3R03PosZMask23
private noncomputable def m29 : Nat := certificateQuadGeo3R03PosZMask24
private noncomputable def m30 : Nat := (sunMask% ["g3240/"])
private noncomputable def m31 : Nat := certificateQuadGeo3R03PosZMask25
private noncomputable def m32 : Nat := (sunMask% ["g3240/"])
private noncomputable def m33 : Nat := (sunMask% ["g3240/"])
private noncomputable def m34 : Nat := certificateQuadGeo3R03PosZMask26
private noncomputable def m35 : Nat := certificateQuadGeo3R03PosZMask27
private noncomputable def m36 : Nat := certificateQuadGeo3R03PosZMask28
private noncomputable def m37 : Nat := (sunMask% ["g3240/"])
private noncomputable def m38 : Nat := certificateQuadGeo3R03PosZMask29
private noncomputable def m39 : Nat := (sunMask% ["g3240/"])
private noncomputable def m40 : Nat := (sunMask% ["g3240/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [207113, 94133, 203134, 84752, 165440, 32666, 91143, 213921, 76939, 35905, 203207, 272309,
    93277, 130966, 27471, 70409, 198522, 8430, 108568, 102374, 240406, 116004, 79615, 207905,
    45742, 8515, 70554, 130381, 168661, 212071, 82887, 240927, 223008, 245625, 122000, 145270,
    273883, 269024, 150913, 25840, 93014, 8649, 173660, 28593, 280363, 244413, 79638, 31915,
    35251, 48053, 92806, 50141, 156824, 154819, 203263, 116334, 118212, 70782, 52639, 52756,
    52496, 1638, 9141, 3114, 48507, 25685, 47616, 9626, 79352, 245969, 21200, 110356, 198719,
    93358, 102606, 228308, 70816, 217580, 60163, 952, 203290, 122047, 110347, 92826, 104600,
    116250, 203389, 116104, 166517, 52462, 93426, 94190, 189850, 39866, 1469, 38890, 31920, 815,
    145580, 60157, 71005, 102590, 129601, 70583, 163222, 196320, 38738, 20940, 9270, 9498, 77045,
    131046, 178961, 180369, 288254, 110293, 207296, 85582, 75102, 277488, 74826, 221590, 21328,
    212095, 230702, 243856, 95211, 60795, 199136, 61226, 147447, 242111, 96348, 192751, 291317,
    154923, 26605, 229114, 214085, 224309, 3492, 53543, 285096, 130772, 185124, 192817, 75164,
    22962, 224225, 146710, 60870, 157731, 230367, 75288, 231811, 29186, 219340, 54300, 208032,
    172243, 169521, 61936, 61065, 1833, 189981, 154691, 10467, 77510, 129854, 131342, 110897,
    163809, 2446, 107536, 53604, 152155, 49604, 180436, 151593, 10822, 157708, 40396, 138477,
    51342, 120666, 228374, 53147, 116825, 85641, 51188, 75236, 75255, 154893, 141364, 85755,
    191426, 206391, 110616, 83527, 235739, 54476, 207402, 3524, 168982, 259582, 146183, 249625,
    41253, 62026, 173869, 214288, 123129, 158229, 32025, 219628, 30273, 116532, 112203, 116589,
    277354, 91621, 182069, 63372, 97364, 49014, 72179, 72199, 2872, 108995, 97427, 308146, 61736,
    141672, 123485, 130884, 231345, 12899, 146700, 182245, 80846, 53201, 77212, 151435, 146812,
    137309, 110761, 129137, 53633, 71962, 131470, 96160, 23276, 111320, 85972, 216427, 214315,
    123172, 11341, 29316, 61615, 208460, 96989, 94674, 124276, 26769, 138023, 103188, 118736,
    172465, 185857, 224585, 142276, 138621, 142547, 13163, 111486, 163471, 158011, 86045, 97159,
    112268, 3658, 167304, 54950, 248354, 32051, 2625, 182175, 34281, 72767, 237645, 197949,
    212636, 172554, 147029, 48131, 2729, 40260, 49617, 219685, 191282, 22635, 50230, 4092, 56005,
    131667, 268762, 50089, 225034, 147132, 257003, 117324, 185948, 279308, 22728, 97415, 182223,
    80769, 158672, 152494, 144697, 78235, 235579, 281603, 163737, 49045, 46462, 174956, 111897,
    27928, 154758, 112514, 249911, 158725, 257282, 77356, 83872, 146582, 32429, 96893, 81168,
    119270, 50341, 12918, 182363, 146657, 146685, 152725, 188419, 36825, 285171, 83980, 86824,
    96136, 33565, 75437, 122541, 172341, 290517, 84987, 82504, 95344, 142690, 199548, 116546,
    303745, 135884, 135433, 2490, 217326, 100860, 72729, 208497, 158061, 34210, 105107, 87235,
    107808, 72109, 223450, 4934, 241966, 151607, 23546, 47513, 246126, 197653, 235085, 78155,
    241977, 237750, 224842, 37613, 152387, 11484, 72941, 232503, 83253, 163985, 132098, 135475,
    219509, 146480, 166130, 151714, 11531, 168874, 249832, 112589, 245044, 158807, 151772, 76341,
    167271, 13651, 4532, 63623, 232530, 56040, 49656, 174027, 241637, 138857, 54210, 94746, 34065,
    172434, 211374, 41666, 185898, 112331, 48933, 236945, 208575, 81043, 29899, 224822, 72153,
    62506, 72271, 22838, 79733, 64021, 14067, 271098, 272412, 237287, 235765, 125008, 282557]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [237876, 129644, 256686, 314625, 266770, 236210, 200069, 164157, 284626, 314643, 179349, 300306,
    105767, 314657, 314676, 281667, 232702, 225350, 219865, 200199, 310036, 159255, 166856,
    132388, 191597, 166248, 159359, 132527, 314697, 157031, 273532, 300617, 193544, 272508,
    314713, 287592, 310570, 314726, 179474, 109169, 139443, 314748, 194604, 209031, 42193, 34530,
    198125, 159561, 314766, 42278, 108193, 23834, 139480, 225627, 220088, 181190, 192934, 192959,
    216565, 148075, 139518, 196508, 148096, 98508, 314782, 106217, 5733, 309481, 42393, 232989,
    184685, 185426, 200538, 310478, 182539, 159776, 24041, 244633, 81393, 176479, 169994, 142609,
    184375, 297627, 132944, 170063, 159960, 256987, 94804, 164460, 160026, 31009, 148420, 274645,
    191946, 73481, 302827, 160159, 309522, 314795, 242610, 160223, 164538, 15481, 194792, 209359,
    298435, 170291, 283681, 205393, 229749, 310269, 181260, 209407, 226076, 180673, 278333,
    261153, 281903, 121556, 314812, 242809, 139925, 119318, 118808, 119338, 314067, 314826,
    140012, 129033, 133288, 297867, 66491, 6222, 278374, 267160, 307545, 193933, 119363, 43061,
    314846, 93193, 278460, 267246, 242854, 130899, 281487, 66552, 129745, 121855, 43294, 304655,
    31107, 43299, 125982, 274814, 176758, 238326, 6574, 276180, 43396, 113271, 194978, 24360,
    294177, 201166, 288671, 287842, 117580, 195101, 254766, 122797, 314859, 140286, 148657,
    314866, 15958, 187106, 148766, 148811, 292066, 16052, 130956, 277394, 266112, 126369, 201446,
    311135, 209776, 92173, 231110, 226426, 275925, 228585, 117657, 16410, 265813, 314885, 266361,
    190889, 275838, 277841, 56855, 160902, 265846, 284447, 226566, 294663, 285031, 228592, 226604,
    113782, 187323, 314911, 314923, 250986, 269984, 126606, 113845, 161162, 187381, 133999,
    173183, 314935, 170809, 307963, 255081, 191130, 236418, 314957, 255114, 190903, 167618,
    181333, 113984, 278603, 218069, 195467, 259392, 212734, 314969, 314979, 314994, 277408, 57128,
    161299, 118832, 235481, 315019, 117741, 229029, 294695, 95057, 300360, 209967, 229072, 57335,
    295172, 182897, 309431, 315031, 89477, 283872, 297256, 217800, 286179, 44060, 57536, 280317,
    182967, 244201, 155851, 291812, 215548, 302471, 89670, 149301, 157211, 275401, 315055, 222801,
    89799, 243165, 284777, 17039, 142051, 255291, 304281, 230595, 220878, 315062, 50597, 315082,
    68070, 114548, 189554, 290464, 201811, 207768, 205738, 68170, 201877, 220935, 81643, 245730,
    264703, 84608, 167703, 195746, 143431, 263639, 136515, 302653, 227008, 134533, 121925, 68275,
    261049, 198376, 149676, 161748, 292354, 297341, 149716, 44579, 315090, 164951, 149748, 227116,
    308032, 161844, 300980, 315108, 177849, 280217, 90163, 315133, 267593, 294257, 180734, 68401,
    7913, 174602, 28232, 177929, 315140, 303331, 44789, 134752, 141048, 136724, 197426, 202263,
    44838, 38347, 301738, 235942, 17923, 17995, 188843, 58212, 288279, 310827, 210414, 18189,
    103873, 171412, 268429, 272068, 68862, 179994, 247483, 205744, 262847, 210570, 315167, 315178,
    271885, 289729, 297464, 127594, 127600, 45208, 288143, 45269, 196170, 69361, 313236, 234613,
    315198, 216832, 218465, 150180, 303432, 303470, 99832, 253369, 74362, 178655, 156202, 292682,
    99899, 178658, 188222, 244749, 298592, 288194, 228936, 196263, 185342, 315215, 123574, 121400,
    115611, 47000, 162913, 267959, 74466, 312161, 25149, 309115, 234796, 310858, 153951, 58898,
    298365, 228839]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [8094]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 30 m2 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [8094]
private theorem eq3 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, 1, 4) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c4c0 : List Nat :=
  [28286, 28302, 55, 75799, 198476, 76652, 207891, 277651, 38713, 32319, 81908, 28330, 339, 51693,
    28372, 198015, 109798, 51716, 8232, 69985, 32257, 266590, 197987, 76673, 8278, 75904, 95803,
    51903, 198485, 74707, 25498, 269, 70078, 120427, 468, 8537, 25919, 70127, 141204, 8436,
    150793, 28507, 59172, 20726, 28336, 76728, 8906, 145258, 25665, 685, 27435, 192628, 95821,
    108577, 27352, 59551, 48355, 79231, 59273, 228180, 193437, 28570, 110276, 71083, 75066, 25658,
    175139, 36438, 249172, 77819, 116227, 25558, 59331, 100244, 59406, 49557, 35900, 110313,
    120067, 79942, 33271, 33467, 33191, 145602, 39897, 96201, 163260, 60257, 47608, 8681, 21344,
    52584, 85516, 48474, 143746, 154599, 60073, 136589, 128252, 9316, 76102, 145528, 76017,
    104523, 35244, 110208, 237502, 178983, 142845, 168842, 60116, 48456, 82240, 91493, 76955,
    180616, 120434, 52305, 224186, 877, 75114, 47242, 60469, 49527, 145453, 21007, 95952, 32408,
    145306, 197210, 218541, 95184, 130567, 60104, 52687, 192758, 9675, 29431, 71674, 116339,
    212518, 168778, 21023, 60411, 203266, 28932, 131366, 246060, 131442, 166176, 163324, 70752,
    33244, 93367, 218181, 145555, 204135, 76960, 168047, 107505, 277479, 145318, 277692, 52148,
    35957, 35668, 93551, 173726, 77850, 252123, 109424, 171880, 91546, 61348, 48121, 94538,
    118276, 72654, 212569, 11197, 61512, 171902, 13625, 257189, 993, 60001, 71212, 110054, 171936,
    52338, 1898, 82942, 59877, 27521, 116045, 198894, 248347, 218960, 104636, 10914, 3290, 206022,
    269288, 240221, 26499, 32831, 287099, 53476, 271893, 174875, 123924, 80596, 151538, 154705,
    169283, 190733, 29606, 11949, 22570, 104732, 231497, 71150, 185873, 244012, 167334, 263462,
    50244, 46404, 30558, 237560, 158785, 61815, 116729, 96871, 188386, 4651, 5166, 3090, 47416,
    102727, 100602, 28887, 95726, 103119, 207365, 50155, 248668, 205906, 155130, 1759, 60893,
    218745, 231995, 110472, 294000, 137243, 146077, 3336, 85849, 94515, 61396, 61434, 172005,
    281574, 61105, 40166, 146153, 33717, 119013, 111290, 191241, 191212, 221743, 175307, 212143,
    54627, 111375, 11956, 111398, 103170, 213583, 218124, 194457, 158522, 144221, 212614, 184975,
    93470, 3585, 105066, 112242, 3673, 79981, 3706, 82023, 86511, 29822, 165858, 232153, 124697,
    124744, 37501, 299022, 131889, 243905, 180472, 87338, 108966, 12347, 158653, 50999, 274137,
    179150, 96619, 229603, 13469, 235005, 282772, 193272, 172590, 23626, 62718, 63527, 219696,
    81163, 155351, 112619, 71181, 76073, 4423, 51048, 265582, 62871, 22876, 208619, 22095, 63993,
    41801, 213377, 87165, 218266, 103545, 5147, 154788, 47433, 1572, 52878, 83399, 208131, 10876,
    155167, 26163, 118579, 180628, 85807, 138304, 50065, 253675, 60617, 206749, 248799, 246093,
    116891, 122098, 72635, 110804, 37288, 123159, 10721, 222405, 23222, 116957, 129970, 55855,
    55859, 185182, 234971, 230482, 131635, 217538, 48908, 86489, 204853, 97242, 131850, 63204,
    12255, 158376, 105193, 239431, 124423, 63850, 212170, 183758, 189964, 103417, 40766, 80762,
    224802, 142921, 131527, 40822, 50258, 50877, 116656, 147137, 213708, 5022, 237550, 13478,
    111706, 81110, 107718, 199354, 30562, 63477, 246290, 93773, 147232, 33936, 137285, 315217,
    172622, 62796, 111917, 41008, 102457, 72292, 104916, 294143, 224971, 78260, 12860, 37749,
    206702, 152678, 105465, 54135, 56074, 120857, 56102, 152739, 305958, 186148, 310122, 132150,
    296037, 272436, 310137, 315233]
private theorem eq4c0 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 3, 4) (1, 1, 0) c4c0 =
  m4c0 := by decide +kernel
private noncomputable def c4c450 : List Nat :=
  [289105, 87518, 186226, 266812, 278235, 186276, 64490, 309310, 64582, 315252, 14524, 285373,
    137451, 302298, 5416, 81355, 311654, 310799, 84153, 176254, 159548, 194645, 302232, 314025,
    315278, 190070, 242560, 109235, 76365, 287677, 291989, 204231, 258003, 174181, 34576, 251953,
    310236, 292002, 112781, 194765, 200853, 238215, 298942, 209477, 56493, 43078, 125927, 226268,
    27987, 209518, 281969, 315292, 189425, 195031, 66850, 240910, 121034, 315309, 196720, 113524,
    31182, 143369, 16395, 239668, 197327, 135585, 265834, 273819, 89005, 126469, 315319, 289464,
    126546, 279941, 180341, 282094, 94988, 296305, 113927, 113949, 315339, 296695, 195502, 195532,
    277102, 247238, 272986, 153400, 161603, 258360, 270241, 268415, 81611, 315359, 7643, 179815,
    229989, 167689, 205704, 161653, 195707, 308344, 304073, 267550, 302667, 149520, 173228,
    212018, 155948, 229152, 114753, 177764, 24780, 149797, 171094, 305749, 68444, 266270, 68471,
    177959, 295123, 127203, 68499, 267649, 24820, 312776, 269213, 217859, 18093, 99112, 90579,
    310517, 202517, 217876, 249479, 212990, 309747, 310372, 252381, 267871, 251600, 291787,
    178433, 183349, 251696, 307838, 19585, 46934, 32193, 19630, 211838, 46983, 298999, 315366,
    312139, 289811, 102016, 91070, 288227, 150637, 19898, 150651, 178835, 100096]
private theorem eq4c450 : m4c0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 3, 4) (1, 1, 0)
  c4c450 = m4 := by decide +kernel
private theorem eq4 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 3, 4) (1, 1, 0) (c4c0 ++
  c4c450) = m4 := (fastChain eq4c0 eq4c450)
private noncomputable def c5 : List Nat :=
  [81883, 69887, 47080, 49888, 69900, 47159, 92299, 192619, 203171, 28492, 94362, 104141, 8498,
    69982, 157515, 51434, 85327, 47100, 31752, 293024, 219212, 109927, 151058, 51879, 35220,
    39385, 115977, 206357, 123592, 102573, 104427, 9062, 222677, 118231, 94600, 241236, 39742,
    92336, 59223, 45746, 104159, 168644, 39596, 82460, 48520, 217126, 228281, 107482, 137121,
    110929, 95361, 91678, 199109, 32233, 48329, 36575, 47215, 100721, 145363, 75992, 85529,
    217204, 223824, 59620, 151224, 94470, 25975, 240495, 102613, 31974, 96086, 222197, 204980,
    157674, 123963, 93602, 32861, 240571, 36960, 136817, 208523, 303777, 86537, 102097, 279466,
    152333, 131966, 259679, 108032, 93250, 199893, 97934, 200089, 159153, 220147, 254579, 261987,
    122687, 279614, 229765, 235342, 312215, 315390, 230116, 293807, 310347, 202802, 19415, 19684,
    289853]
private theorem eq5 : m4 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [35101, 74556, 126, 92299, 51600, 224027, 47159, 192619, 203171, 47101, 32233, 118934, 219212,
    8359, 104141, 115856, 109836, 35220, 102573, 92336, 211197, 102545, 49476, 20384, 196960,
    85406, 74647, 77104, 79316, 39385, 9062, 31712, 213632, 107501, 25975, 214175, 296842, 239908,
    246349, 104427, 9204, 1504, 145363, 21524, 118231, 49968, 94600, 82460, 76001, 59620, 48520,
    168345, 84889, 163245, 185640, 142661, 52573, 228281, 206357, 261087, 138350, 245550, 110933,
    118190, 213351, 217204, 154356, 74852, 25959, 52750, 253526, 217126, 48598, 76917, 60550,
    77888, 2202, 116424, 48776, 173846, 218554, 27813, 29268, 131584, 92611, 91678, 279466,
    146599, 168644, 241808, 85529, 71097, 123111, 96078, 29111, 104495, 168053, 9732, 102613,
    107482, 35194, 36658, 167294, 124010, 77222, 137838, 61386, 27801, 185352, 123963, 13049,
    269049, 62072, 35341, 181002, 269297, 189235, 13170, 179091, 224621, 2577, 102097, 63820,
    111579, 78099, 194092, 30501, 185815, 4201, 79286, 40314, 259679, 145869, 108032, 4477, 22889,
    63655, 63674, 49130, 83906, 199893, 97934, 200089, 220147, 191894, 284748, 271107, 175059,
    166014, 188704, 161340, 57409, 272969, 137732, 149241, 89625, 257152, 155877, 149416, 293646,
    307298, 255618, 57863, 273155, 290070, 315404, 293807, 310347, 19684, 289853]
private theorem eq6 : m4 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [36314, 69887, 51539, 47949, 47080, 240043, 25271, 8198, 58945, 47100, 28492, 74556, 94362,
    59452, 157515, 189152, 85406, 92336, 59223, 190549, 293024, 129098, 20384, 109927, 52559,
    75039, 104427, 96054, 39742, 151058, 51879, 70175, 48487, 224136, 52859, 71097, 21695, 116150,
    33251, 185640, 151527, 235037, 29268, 131429, 204768, 54850, 104159, 100721, 1124, 205877,
    222677, 100418, 223824, 151224, 46217, 116807, 102613, 86217, 116424, 27813, 173964, 40550,
    157674, 123963, 36960, 179101, 86031, 2577, 208523, 303777, 199669, 37693, 49058, 108032,
    122223, 272282, 55651, 261987, 122687, 56772, 67534, 270000, 230814, 205519, 31359, 312795,
    270684, 294820, 310347, 210841]
private theorem eq7 : m4 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 7, 8) (1, 1, 0) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 30 m7 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [36314, 74556, 240043, 94362, 82233, 32233, 8359, 102545, 85406, 92336, 211197, 48487, 157515,
    189152, 109927, 123752, 1504, 70443, 118163, 154810, 168735, 296842, 109836, 85211, 190549,
    293024, 224136, 52695, 93403, 25959, 239908, 174883, 50800, 102355, 118231, 46217, 310102,
    180786, 151527, 118190, 70175, 25610, 241808, 100720, 205877, 93046, 222677, 74852, 21695,
    168345, 138350, 77530, 9204, 75992, 94600, 116807, 253932, 237480, 93572, 136236, 197563,
    2202, 77222, 145849, 10521, 179074, 13049, 104704, 54850, 180961, 111579, 152479, 63655,
    100418, 223824, 151224, 59605, 95266, 253526, 207994, 228281, 181505, 130345, 2046, 157899,
    146089, 121431, 27801, 129158, 185352, 29591, 204186, 131429, 10674, 272392, 240571, 204776,
    35341, 165766, 194059, 53736, 181002, 86031, 97149, 208523, 86555, 92611, 78099, 111595,
    185815, 261612, 152333, 2841, 204915, 180985, 111131, 124959, 145869, 13610, 279614, 314512,
    280802, 289323, 56747, 160499, 312215, 113345, 300816, 56772, 168612, 188704, 161340, 272969,
    136181, 303646, 89625, 216732, 183025, 234039, 155877, 253003, 74047, 17519, 202172, 149924,
    210353, 17861, 118856, 290070, 310347]
private theorem eq8 : m4 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 5, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c9c0 : List Nat :=
  [74556, 32233, 192619, 154043, 198476, 75799, 207891, 277651, 38711, 32319, 51685, 203171,
    183651, 118934, 8359, 76701, 266590, 102545, 32257, 115856, 75904, 269, 198485, 32746, 109836,
    141204, 79316, 51903, 211197, 192628, 20472, 28336, 35220, 76728, 173677, 8537, 25665, 77104,
    118190, 8906, 150884, 228180, 20600, 223594, 240048, 59537, 52104, 59528, 47274, 143746,
    110313, 49476, 171833, 71674, 29111, 100244, 241808, 101687, 9855, 116227, 145528, 79942,
    27356, 85211, 288394, 102363, 150861, 263656, 249172, 145602, 49557, 52584, 21524, 74852,
    145453, 168053, 197210, 214175, 296842, 85406, 1504, 93046, 31712, 96201, 91493, 59877,
    130487, 120342, 110276, 71083, 94600, 203347, 120067, 118163, 154599, 107505, 145318, 165458,
    239908, 27660, 77819, 116784, 118245, 157618, 84889, 207132, 198749, 52148, 75114, 26425,
    76917, 228281, 108743, 184085, 163320, 9675, 39897, 39695, 168345, 253526, 9732, 206357,
    52687, 29431, 145388, 3100, 310102, 867, 35668, 83472, 146077, 212561, 9204, 192758, 100720,
    48456, 171940, 48598, 95184, 77850, 248668, 50941, 35303, 40418, 91260, 141350, 206022,
    240221, 91546, 214281, 77996, 83550, 208054, 240985, 138350, 174883, 145849, 118276, 2394,
    219349, 130567, 80596, 166190, 116922, 22570, 266661, 48873, 199332, 70752, 102727, 93367,
    49968, 1193, 100602, 104535, 35194, 205906, 72481, 107576, 208122, 141473, 181911, 104636,
    10914, 124245, 221680, 172204, 33707, 193459, 3336, 130551, 2202, 61434, 10438, 218554, 40538,
    185352, 169283, 77530, 219544, 77268, 111290, 109568, 131442, 55788, 221743, 240571, 231497,
    35341, 199510, 165766, 269297, 185873, 109547, 30336, 232153, 124697, 278130, 30400, 92611,
    61673, 168189, 72873, 280439, 72971, 83802, 124959, 30558, 111786, 63527, 96767, 62871, 49130,
    54232, 178983, 36658, 83397, 167294, 155130, 1759, 198899, 185761, 109424, 208131, 93572,
    197563, 85763, 85807, 121431, 137838, 27801, 3441, 110694, 241907, 175433, 129158, 189916,
    110933, 241357, 10674, 55835, 228901, 269049, 217296, 111375, 23329, 219459, 71533, 54741,
    224563, 53736, 180996, 13170, 124669, 245440, 214227, 137318, 180961, 131645, 224621, 242156,
    138648, 86511, 91638, 188488, 41388, 54005, 111579, 78099, 103402, 180472, 12347, 156983,
    21970, 152373, 242250, 208317, 199312, 138443, 167351, 184111, 179032, 147182, 111131, 62622,
    282772, 237560, 33936, 259692, 154146, 305086, 152620, 22056, 154192, 61815, 13610, 146599,
    97696, 206702, 63655, 86793, 54135, 213377, 4625, 218266, 138893, 203664, 249727, 83363,
    47425, 142866, 248347, 288975, 274041, 10088, 2046, 120375, 224539, 313909, 61036, 145822,
    172005, 230901, 36898, 184456, 219598, 13049, 55859, 132058, 276720, 137009, 199571, 217538,
    105086, 244012, 112274, 101780, 97242, 55034, 141584, 131889, 185815, 40735, 243905, 78140,
    87338, 112344, 83231, 152289, 2841, 122163, 180985, 117351, 124497, 81110, 107718, 179050,
    193272, 112419, 32994, 315217, 152572, 37724, 111917, 104916, 54111, 208623, 152678, 105465,
    13686, 124857, 203484, 186148, 165900, 139162, 310141, 257044, 158935, 315233, 205155, 97914,
    186226, 284302, 266812, 105729, 315412, 174053, 30807, 232705, 309310, 132311, 42020, 189992,
    105845, 205236, 315428, 244854, 302298, 132466, 147790, 303032, 275892, 159495, 167488,
    315444, 235223, 23868, 315457, 81377, 14845, 301698, 254430, 42480, 190070, 291958, 285387,
    291989, 91895, 182600, 15174, 5908, 191894, 284748, 259712, 56197, 139783, 174994, 73532,
    225941, 306867]
private theorem eq9c0 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 1, 4) (1, 1, 0) c9c0 =
  m9c0 := by decide +kernel
private noncomputable def c9c450 : List Nat :=
  [15552, 262124, 220248, 6071, 246724, 302038, 170416, 88546, 94885, 246755, 314512, 27987,
    209518, 281969, 291094, 160499, 195031, 66827, 177136, 113345, 277510, 315390, 300838, 240910,
    315309, 196720, 303988, 144147, 7101, 226510, 267361, 288862, 197327, 195334, 279246, 275189,
    211508, 201511, 315483, 271107, 315319, 290436, 292230, 180341, 228621, 315502, 113939,
    183939, 168612, 161261, 144024, 252227, 224014, 119951, 315505, 260077, 315529, 272969,
    303646, 205611, 89625, 281138, 315542, 155877, 315560, 126953, 24635, 255317, 68084, 179815,
    277232, 289573, 229989, 74027, 134457, 315570, 74047, 195707, 315592, 308344, 315615, 149447,
    81658, 263545, 264830, 247352, 177777, 237259, 243442, 315631, 261369, 57863, 234234, 315640,
    260928, 68436, 202172, 114900, 84671, 149924, 210353, 306444, 84708, 58038, 24820, 190660,
    270546, 38352, 307338, 290070, 165101, 217859, 313411, 278901, 310517, 68883, 101317, 229065,
    297914, 106845, 315404, 310347, 297575, 175132, 118004, 227731, 183349, 230218, 213894,
    184012, 19521, 315662, 251696, 315672, 46983, 196893, 165366, 104079, 91070, 315687, 19898,
    19919]
private theorem eq9c450 : m9c0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 1, 4) (1, 1, 0)
  c9c450 = m9 := by decide +kernel
private theorem eq9 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 1, 4) (1, 1, 0) (c9c0 ++
  c9c450) = m9 := (fastChain eq9c0 eq9c450)
private noncomputable def c10 : List Nat :=
  [35101, 28286, 28302, 47159, 51600, 126, 82233, 198015, 47101, 55, 219212, 81908, 104141, 70078,
    150793, 75899, 8278, 59132, 509, 8835, 47608, 75842, 76673, 92336, 74647, 193437, 25496,
    39385, 28570, 75066, 28372, 28507, 59331, 196960, 33467, 175139, 168644, 82240, 60257, 468,
    20385, 36438, 59406, 104427, 59620, 163260, 243875, 33271, 8436, 154356, 163245, 36712, 163,
    8232, 213632, 35900, 218181, 797, 47242, 48776, 110526, 72654, 52784, 36575, 168842, 47416,
    76102, 118231, 93403, 1898, 1572, 21270, 168778, 25975, 9110, 76955, 21007, 21023, 52573,
    94538, 245550, 61512, 190602, 257189, 213351, 85516, 33244, 27586, 82460, 52750, 76017, 95952,
    27521, 28654, 204145, 61348, 61396, 290786, 123924, 110804, 29268, 190733, 146966, 171902,
    23222, 54627, 212614, 179091, 3706, 37501, 46361, 40314, 13469, 152415, 152460, 219696,
    224689, 41801, 112714, 5166, 49527, 60116, 110054, 48474, 76001, 123111, 118673, 60550,
    218745, 218960, 10876, 206616, 10097, 77888, 54486, 281574, 72635, 54500, 123159, 222405,
    147019, 62072, 11949, 29685, 11956, 144221, 172505, 183696, 254019, 169596, 189235, 93470,
    105066, 3673, 48908, 124744, 102097, 167334, 191377, 121528, 279466, 152332, 124485, 96619,
    237550, 13478, 199354, 62718, 259679, 93773, 137285, 145869, 33012, 151753, 41008, 147294,
    81163, 112556, 76073, 61834, 4434, 13625, 4477, 146565, 87129, 50308, 37749, 22095, 62955,
    63993, 63674, 103545, 26994, 152739, 296037, 186276, 64488, 241459, 303040, 154216, 34580,
    249064, 279941, 130353, 166014, 126651, 168254, 243075, 299707, 161340, 195532, 137732,
    264552, 270241, 211607, 264597, 177526, 234039, 7643, 134442, 78765, 161653, 149416, 195717,
    291792, 229152, 177764, 149797, 255618, 252336, 273155, 305749, 301627, 142789, 312776,
    315704, 301493, 217876, 293807, 19684, 100096]
private theorem eq10 : m9 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [81872, 35101, 20084, 51544, 47075, 58937, 96, 8112, 70078, 51646, 69973, 25426, 76665, 28372,
    25496, 77162, 75899, 185600, 70297, 196960, 47970, 36438, 59406, 8232, 8278, 154356, 35900,
    100312, 231288, 509, 93403, 35639, 283150, 75842, 27395, 49527, 21007, 21023, 26448, 96093,
    101722, 222676, 110054, 165490, 27586, 52878, 104216, 204432, 143780, 206616, 10097, 146202,
    100758, 110955, 95332, 62072, 22524, 13117, 214420, 40659, 83725, 46361, 191377, 72222,
    259679, 46417, 156714, 111870, 145869, 11543, 102160, 136139, 97603, 71604, 108065, 87129,
    50308, 37749, 62955, 77790, 37770, 132029, 22929, 83906, 218279, 315727, 221908, 170006,
    176528, 125483, 173284, 301493, 183118, 18108, 183132, 247717, 174648, 19684, 315730, 269008]
private theorem eq11 : m9 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [36314, 25426, 28302, 240043, 94362, 8112, 133, 55, 82233, 35121, 49469, 70078, 69985, 150793,
    81908, 76673, 28507, 339, 33271, 49506, 25558, 8436, 28372, 32706, 468, 213531, 8232, 217491,
    48487, 51852, 48355, 293038, 109927, 74707, 157515, 190694, 205877, 110208, 237482, 131103,
    50751, 36438, 76841, 39581, 116310, 180616, 224186, 277692, 180786, 93063, 38786, 25658,
    59370, 75066, 76960, 218541, 27541, 35957, 47242, 246060, 190549, 33191, 85516, 213633, 1898,
    154810, 95726, 120434, 144639, 61348, 61396, 290786, 271246, 59273, 25610, 9316, 52695, 47416,
    35900, 52655, 21695, 95266, 218181, 76955, 116807, 60411, 277479, 168735, 110589, 146089,
    260760, 122415, 94538, 154705, 104704, 29822, 165858, 167334, 40699, 274137, 77666, 96619,
    55442, 13625, 55531, 152628, 50800, 60104, 49527, 60116, 28732, 110054, 151224, 59605, 168778,
    243900, 181505, 26163, 131194, 138304, 50065, 206749, 32831, 246093, 122361, 110804, 179074,
    191241, 152167, 54627, 23317, 93470, 105066, 2540, 41312, 112242, 158264, 53829, 3673, 48908,
    86489, 204853, 82023, 124744, 86555, 37501, 13282, 192854, 147061, 181031, 62430, 107889,
    158653, 278152, 152333, 50258, 237550, 144555, 199354, 246290, 93773, 137285, 145869, 172622,
    33012, 102457, 71181, 76073, 93809, 94710, 96871, 37749, 163791, 47816, 87365, 257189, 116741,
    63701, 112781, 194765, 220267, 113016, 310299, 56495, 43078, 274786, 259848, 201018, 315292,
    126057, 254769, 256759, 264408, 56772, 16395, 239668, 126469, 187407, 315339, 296695, 205561,
    161340, 258360, 264597, 268415, 7643, 161653, 195717, 187739, 17519, 229152, 177764, 296831,
    294394, 266270, 127203, 312776, 315704, 118856, 270638, 68918, 288348, 315748, 19630, 19684]
private theorem eq12 : m9 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 3, 8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 30 m12 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [81872, 51544, 20084, 28302, 51600, 69973, 203194, 8112, 76665, 51646, 217491, 25426, 8232,
    109822, 82233, 59273, 47101, 25496, 509, 59106, 32706, 198577, 154554, 71117, 190694, 95155,
    32874, 59331, 157515, 59370, 36438, 25610, 20385, 70297, 283150, 38900, 237482, 48487, 8436,
    52655, 21695, 1898, 116310, 82946, 95266, 28580, 313921, 110153, 9943, 93403, 75066, 82240,
    240805, 144600, 10097, 144639, 157906, 263477, 102457, 71604, 108065, 163791, 116741, 63701,
    55, 92398, 21105, 27664, 52695, 151224, 59605, 21270, 116807, 104216, 110066, 311445, 75174,
    204432, 198894, 296484, 218960, 198957, 155167, 231999, 53230, 110589, 75275, 146093, 32831,
    179074, 37303, 96239, 152167, 23317, 11917, 136768, 62072, 22524, 296890, 183696, 254019,
    192868, 53988, 204699, 147061, 12267, 83725, 203624, 46361, 191377, 4101, 46417, 97497,
    158704, 62743, 96871, 152628, 50308, 47816, 152739, 132572, 152849, 236262, 315278, 221908,
    186574, 233134, 176528, 125483, 133140, 267001, 303685, 286159, 16395, 7159, 293478, 118856,
    128772, 288348, 135264, 241678]
private theorem eq13 : m9 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 1, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c14c0 : List Nat :=
  [81872, 20084, 51544, 74556, 8112, 32257, 138011, 25580, 213935, 51646, 192630, 144393, 163,
    28358, 32868, 76701, 228180, 25496, 49476, 211197, 108568, 8485, 116012, 509, 45728, 20385,
    8436, 70297, 207923, 244568, 108743, 645, 223816, 165458, 171846, 85486, 77154, 47741, 9251,
    38900, 198749, 32409, 110153, 108791, 228868, 137050, 36658, 231288, 35670, 230828, 241338,
    273752, 76917, 100312, 79363, 52182, 203263, 116334, 93046, 49968, 39897, 116784, 123111,
    21270, 48589, 92398, 48061, 222676, 31915, 9943, 198624, 82946, 1327, 118163, 9143, 245983,
    74815, 71196, 102363, 165490, 70816, 85360, 52496, 25975, 104216, 145580, 52784, 45922,
    151141, 70782, 27660, 145388, 163271, 171940, 184085, 1469, 110182, 142866, 26440, 74893,
    248345, 206005, 96093, 242097, 151884, 165734, 141348, 93572, 22281, 259504, 204458, 124245,
    60965, 27608, 191228, 141370, 83500, 175267, 157763, 146093, 245691, 77096, 136077, 266284,
    83153, 92765, 107536, 40218, 55788, 26242, 28687, 198719, 38801, 91204, 104548, 83397, 167172,
    71753, 138477, 50941, 216293, 167294, 296484, 91260, 302947, 53187, 197563, 155177, 193459,
    110933, 96136, 241357, 119803, 110955, 184456, 185742, 104695, 228901, 111320, 46114, 13100,
    13117, 229356, 199820, 48146, 208546, 54005, 97323, 40659, 117245, 185815, 203624, 280386,
    77603, 75558, 111870, 158704, 163739, 263477, 80784, 136139, 151772, 54111, 4434, 62871,
    51056, 71604, 50308, 146582, 130886, 49654, 79735, 32561, 2969, 23690, 37770, 54210, 94746,
    14050, 96925, 10097, 145775, 231999, 208027, 297681, 85807, 121431, 261061, 33347, 206036,
    146856, 96239, 54654, 62058, 13049, 123129, 214315, 84987, 208185, 219459, 142698, 35341,
    214328, 183696, 182131, 269297, 13170, 112331, 192868, 204698, 232416, 179130, 83725, 163685,
    50230, 41768, 103402, 246126, 197653, 26828, 26851, 4101, 276781, 112344, 136354, 143495,
    156714, 49045, 35732, 80023, 237003, 154146, 37724, 305086, 97603, 93507, 147353, 206800,
    179200, 83872, 152650, 208255, 22929, 4625, 192751, 230367, 94569, 71496, 71533, 37527,
    124918, 37546, 193362, 151607, 111083, 46417, 97497, 228434, 40347, 152622, 265286, 207022,
    208623, 12836, 190779, 213377, 203484, 131546, 13773, 61842, 131783, 297741, 290572, 315727,
    237287, 181047, 315763, 132180, 158935, 208706, 181083, 271456, 307841, 164127, 315778,
    200061, 87550, 200069, 182419, 50357, 225435, 244854, 315798, 191622, 81338, 109121, 132527,
    152809, 219951, 132572, 186417, 235779, 244873, 14639, 272508, 105975, 311672, 219188, 167492,
    148156, 274564, 200538, 65624, 148231, 159776, 266919, 65680, 296997, 155544, 179539, 15081,
    169992, 142964, 297010, 132886, 46590, 166318, 182600, 170063, 315818, 176528, 36262, 94804,
    298393, 258938, 160041, 314366, 287757, 204241, 164485, 200806, 291038, 313868, 160192,
    267001, 211429, 287767, 88266, 73532, 128490, 160252, 175011, 310487, 315836, 88281, 225941,
    283681, 231761, 160330, 56320, 180687, 191015, 66413, 15631, 301139, 15699, 287798, 304641,
    299113, 43299, 32625, 176758, 235380, 238326, 50404, 56666, 315844, 287828, 259867, 66679,
    140198, 43396, 265716, 309615, 261015, 226304, 204489, 275018, 262260, 311352, 148944, 261304,
    282023, 269894, 173060, 315867, 133748, 177357, 260590, 240910, 315309, 275066, 209776,
    216662, 267278, 126417, 286326, 313839, 315887, 303988, 251988, 314885, 140582, 195334,
    113573, 133837, 275189, 126469, 126497, 255760, 173284, 252248, 307338, 290070, 101885,
    189654, 162068, 278877, 79803, 162091]
private theorem eq14c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, -1, 2) (1, 1, 0)
  c14c0 = m14c0 := by decide +kernel
private noncomputable def c14c450 : List Nat :=
  [18108, 109521, 253740, 68722, 299198, 315902, 315907, 211684, 179970, 180023, 90669, 300205,
    272100, 308090, 178231, 255836, 284967, 272124, 150030, 255855, 106930, 50700, 24902, 106947,
    234464, 288883, 118887, 106990, 46868, 294849, 134994, 294439, 196226, 247717, 184012, 150330,
    74331, 258678, 298349, 46930, 45433, 303487, 183454, 189694, 127975, 153862, 171670, 207650,
    263097, 19760, 315928, 135264, 241678, 315687, 154311, 228066, 47042, 315950, 45610, 100174,
    183629]
private theorem eq14c450 : m14c0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, -1, 2) (1, 1, 0)
  c14c450 = m14 := by decide +kernel
private theorem eq14 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, -1, 2) (1, 1, 0) (c14c0
  ++ c14c450) = m14 := (fastChain eq14c0 eq14c450)
private noncomputable def c15 : List Nat := [8094]
private theorem eq15 : m14 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, -1, 4) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [8094]
private theorem eq16 : m14 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, -3, 4) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [47075, 203134, 25430, 165440, 69973, 192619, 32666, 76665, 272309, 203194, 198481, 277651,
    70211, 8537, 154554, 35220, 20600, 273883, 75904, 49951, 20719, 8525, 203207, 207905, 212071,
    198577, 95155, 32746, 115864, 109836, 241808, 118190, 85211, 59877, 36737, 70519, 27352,
    71005, 93277, 283150, 107505, 101687, 93358, 1638, 76154, 20472, 240406, 79316, 59172, 3100,
    116143, 52756, 84889, 50827, 246003, 877, 145528, 71674, 94600, 59605, 240805, 168345, 95211,
    110066, 150987, 116227, 52695, 31716, 203347, 228308, 1898, 118245, 154599, 92447, 110293,
    21328, 100720, 70752, 102727, 49526, 1177, 39695, 103085, 310102, 35194, 22962, 35628, 25685,
    39866, 1193, 143746, 100596, 154819, 29111, 141473, 26448, 83472, 29186, 53633, 184164,
    269049, 172434, 180996, 61798, 12852, 77790, 54232, 110356, 85343, 249172, 48507, 207296,
    102743, 75174, 71763, 248668, 224225, 107576, 181911, 2046, 259537, 53230, 33707, 179074,
    180436, 104668, 116922, 93112, 217296, 55859, 97004, 240571, 230277, 224585, 53736, 142276,
    230946, 266661, 167210, 224781, 158696, 259692, 86718, 26981, 199732, 152628, 232534, 32429,
    231345, 50337, 152725, 21200, 74826, 156822, 253526, 203511, 181981, 85641, 239934, 172204,
    54284, 224539, 205028, 61036, 2159, 83043, 40085, 48820, 155271, 48024, 23317, 63737, 129916,
    172341, 216412, 136768, 62072, 22524, 29316, 208460, 23337, 138031, 167228, 237116, 23453,
    124669, 111541, 147061, 111579, 219685, 23547, 62430, 87338, 179300, 217190, 29899, 166130,
    103498, 152572, 222983, 231505, 208347, 185526, 254099, 93796, 97659, 100696, 119270, 112027,
    30624, 165564, 188401, 36825, 83363, 186148, 218279, 165900, 139139, 93866, 137371, 186211,
    97914, 105629, 315955, 236218, 232728, 300261, 314713, 238106, 275892, 221908, 190070, 46564,
    193589, 228492, 125483, 15174, 274632, 284748, 284593, 160159, 249654, 279574, 139783, 265646,
    205393, 135552, 160397, 88640, 187193, 67017, 177291, 315979, 43788, 282052, 88830, 209772,
    226400, 220712, 265846, 294663, 113691, 188847, 216770, 90393, 165101, 183118, 313411, 278903,
    90511, 271156, 162208, 192397, 99832, 275681, 292682, 222576, 247829, 58745, 315988, 150717,
    19959, 298365, 228839, 107425, 178921]
private theorem eq17 : m14 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, -1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat := [8094]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, -1, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [8094]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, -3, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [58937, 25299, 207113, 84752, 96, 47101, 75899, 269, 109822, 20627, 29102, 8232, 31682, 93014,
    157515, 59106, 32233, 25610, 145272, 109353, 8430, 59370, 21306, 253912, 21105, 55, 28336,
    51903, 59273, 269024, 71117, 77104, 48487, 49557, 48456, 524, 163320, 39578, 9955, 52655,
    21695, 230702, 60229, 33665, 151435, 224563, 116318, 35255, 212095, 47616, 52639, 82240, 9153,
    82856, 28580, 157593, 60795, 110589, 37303, 131470, 96160, 152206, 32027, 219628, 47694,
    245458, 112514, 14023, 97696, 60104, 1504, 118212, 145602, 47346, 151224, 38890, 116807,
    313921, 198067, 155167, 230429, 116377, 118577, 75275, 154893, 212098, 3336, 136615, 122487,
    109568, 232118, 131442, 101722, 157943, 236945, 81043, 12347, 169109, 111917, 77356, 108079,
    56040, 197620, 86793, 13686, 63701, 124857, 105494, 205155, 302298, 291989, 91895, 5908,
    222994, 56197, 303685, 209370, 286159, 274814, 262206, 67120, 260843, 263297, 275093, 140598,
    128772, 210478, 46983, 206973]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, -1, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [74542, 25299, 96, 27322, 168017, 203156, 27429, 75899, 109822, 20627, 31682, 32233, 20372,
    141196, 100211, 104141, 524, 51903, 110254, 55, 28336, 185600, 29102, 253912, 74636, 20748,
    71117, 28402, 51939, 1405, 116318, 48456, 33575, 33665, 47144, 39578, 9955, 21695, 151224,
    91489, 198657, 241882, 282535, 80298, 102699, 157943, 154779, 77819, 47292, 244791, 212095,
    52655, 3117, 28580, 92429, 46279, 60813, 151916, 53284, 242018, 214280, 152206, 112126, 85986,
    130432, 224563, 283543, 50021, 35255, 1525, 53133, 47346, 9153, 85568, 82856, 116807, 39966,
    10290, 237582, 83104, 86812, 100633, 118577, 75275, 154893, 151972, 151435, 223512, 196402,
    122487, 109568, 232143, 13073, 230883, 107768, 116986, 137949, 12002, 189234, 13197, 120722,
    55194, 12347, 13531, 111917, 83865, 105432, 37749, 14023, 197620, 105492, 87456, 87531, 64749,
    302298, 274404, 132466, 313991, 200357, 103711, 159931, 240663, 170201, 222994, 303685,
    223745, 209370, 312909, 220502, 256186, 316015, 226362, 81572, 170611, 126337, 275093, 190874,
    233735, 315699, 106681, 210478, 103832, 251454, 256346]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, -3, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [74542, 47075, 49820, 115853, 25430, 55, 27322, 96, 165440, 203156, 76665, 69973, 192611,
    198481, 203194, 277651, 8525, 154332, 524, 27429, 20627, 29102, 206324, 102640, 36457, 52091,
    154554, 70211, 20600, 28402, 135855, 198577, 277759, 49951, 27352, 47144, 104141, 74659,
    20748, 25935, 36737, 294343, 877, 52253, 185600, 74636, 116143, 52655, 59619, 168347, 216249,
    211914, 110018, 283150, 246003, 180623, 240406, 76083, 1405, 93358, 71117, 75922, 137781,
    27418, 102699, 75840, 51939, 52703, 49526, 103085, 1638, 33575, 80298, 115864, 154779, 48544,
    39578, 9955, 47292, 1898, 52165, 110287, 52385, 35628, 3117, 100596, 198657, 92429, 110066,
    92447, 60528, 141442, 83104, 107576, 145991, 53230, 223512, 214280, 30157, 54589, 197099,
    109961, 141249, 203347, 207296, 47346, 240805, 141227, 29111, 173505, 71763, 32494, 205948,
    108822, 237582, 11660, 79700, 151972, 53284, 284785, 32831, 241921, 152206, 274113, 94660,
    95549, 112126, 85986, 97004, 294571, 130432, 137949, 111462, 189234, 48659, 224781, 111579,
    93733, 203586, 97334, 189060, 63861, 23547, 175488, 158696, 259692, 97693, 5073, 197620,
    30624, 13714, 158754, 214255, 21200, 9541, 50021, 39554, 143746, 118245, 156822, 249791,
    95518, 91384, 10290, 166615, 224225, 60813, 51342, 155106, 1759, 100633, 110544, 92840,
    129697, 151916, 118577, 259537, 22300, 154893, 54284, 242018, 122487, 2159, 71929, 10563,
    48820, 310023, 109568, 53633, 11275, 180436, 75417, 104684, 219578, 216412, 86339, 11917,
    217304, 104704, 22524, 172396, 208460, 13073, 278090, 11367, 92853, 111406, 103143, 116986,
    13780, 230946, 112201, 105048, 23453, 13197, 167210, 144115, 146339, 26813, 83740, 243913,
    78159, 13935, 29899, 143072, 154760, 222983, 83865, 185526, 93796, 96766, 111978, 32101,
    14023, 232534, 194387, 47816, 12890, 152721, 23697, 56093, 188401, 259156, 228355, 64171,
    23767, 137371, 87456, 98318, 87883, 221908, 242556, 103711, 193589, 15143, 106459, 125483,
    170119, 170201, 24217, 229686, 314588, 223745, 254627, 209370, 56343, 312909, 209548, 126012,
    187193, 67017, 250767, 153291, 226362, 149039, 170611, 226400, 126337, 266157, 160875, 233735,
    260006, 202314, 316019, 316043, 90385, 104370, 210478, 103832, 90511, 251454, 74200, 314145,
    115268, 196050, 313471, 35411, 210704, 188133, 18902, 273403, 20062, 256346]
private theorem eq22 : m14 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, -3, 4) (1, 1, 0) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat := [8094]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, -5, 8) (1, 1, 0) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 18 30 m23 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [8094]
private theorem eq24 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, -7, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [25299, 80363, 168017, 51165, 118190, 75813, 28336, 20372, 31791, 273883, 51903, 82998, 109836,
    31682, 253912, 85278, 70126, 310102, 282535, 70741, 241854, 236044, 75904, 123875, 21398,
    241882, 50827, 35194, 46279, 79847, 212071, 85211, 70752, 102727, 48456, 9153, 85568, 154599,
    193259, 240424, 172434, 157943, 224563, 232211, 53736, 12852, 101029, 110293, 21328, 116318,
    39695, 120625, 39966, 175240, 224426, 33707, 155194, 83043, 120679, 154945, 10147, 35993,
    55859, 107768, 23434, 147061, 13388, 12347, 105432, 108655, 138893, 36825, 219736, 315955,
    132466, 313976, 240663, 37914, 303685, 66255, 205393, 286159, 233508, 246867, 269905, 274001,
    216770, 90706, 19959, 20034, 107425]
private theorem eq25 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, -5, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [25299, 80363, 35546, 35144, 51165, 75813, 20372, 31791, 145241, 74591, 51903, 136220, 20661,
    79645, 82998, 102572, 157554, 168384, 70126, 102351, 241882, 138229, 221590, 236044, 189153,
    75904, 79263, 241854, 110293, 48456, 39539, 123875, 151203, 21398, 9153, 9090, 282535, 39763,
    85688, 198818, 197047, 80865, 53586, 119039, 101029, 269328, 116318, 168280, 244791, 49557,
    120625, 154599, 193259, 77404, 175240, 224426, 240424, 83043, 120679, 154945, 237535, 47667,
    199490, 55859, 54802, 232211, 144677, 147061, 180473, 13388, 298638, 108655, 91743, 4585,
    54232, 23717, 83367, 132407, 132466, 137458, 313976, 73455, 157107, 56206, 303685, 66255,
    28004, 308805, 271986, 246867, 247049, 298794, 274001, 270855, 20034]
private theorem eq26 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, -7, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [8085]
private theorem eq27 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, 1, 2) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c28c0 : List Nat :=
  [81872, 25299, 8112, 228145, 25426, 55, 80363, 165440, 115864, 75904, 49951, 32874, 150815,
    70211, 31682, 192628, 109822, 198481, 28402, 51632, 277651, 203194, 49445, 324, 211137,
    198522, 59172, 29102, 51903, 524, 8525, 25854, 20600, 108577, 685, 273883, 82829, 20661,
    85211, 645, 223816, 143479, 8611, 163140, 109910, 190694, 48013, 95155, 294342, 71196, 60104,
    35628, 47292, 244791, 52703, 35255, 49526, 116798, 154599, 241882, 224217, 168053, 52165,
    166489, 217141, 206357, 93078, 154779, 21105, 52655, 103085, 151224, 198657, 59907, 120279,
    1405, 47346, 143746, 168347, 85568, 156822, 877, 94381, 194197, 36737, 33665, 93063, 35194,
    228876, 33270, 21200, 48456, 165490, 33575, 192783, 39634, 92447, 131030, 21328, 213633,
    21695, 1898, 80298, 28649, 74852, 203347, 39554, 82856, 222636, 110066, 45799, 184085, 31712,
    207310, 9153, 116807, 28687, 120625, 104216, 102363, 39695, 10905, 141348, 231999, 128329,
    116825, 245691, 152118, 247971, 94209, 1679, 29111, 22202, 168151, 26440, 60755, 71771,
    142538, 175240, 108822, 137182, 155106, 144600, 147447, 218960, 242097, 124034, 86812, 116377,
    27608, 85743, 32831, 71828, 83043, 172232, 146856, 281373, 265379, 21926, 179074, 131584,
    109568, 180436, 152206, 48024, 219578, 1525, 52496, 206706, 93551, 204432, 198067, 166611,
    50941, 216293, 189884, 22981, 151916, 118577, 259537, 172204, 54359, 266284, 196402, 261061,
    34058, 123639, 121493, 274127, 192817, 142225, 157708, 46279, 10077, 61212, 3239, 107628,
    27762, 23263, 184448, 26769, 37353, 296888, 224563, 12002, 234975, 189060, 48982, 175488,
    138675, 62522, 72199, 206588, 12479, 124959, 136345, 22770, 23626, 245458, 136139, 93796,
    105432, 71604, 14023, 216380, 22937, 54232, 56093, 63008, 180783, 36898, 23317, 216412,
    232368, 22524, 29316, 13073, 55859, 97004, 23337, 107768, 81973, 138603, 105006, 214326,
    291658, 112201, 124669, 167210, 229360, 62214, 124697, 158586, 37527, 192854, 192868, 144115,
    147061, 224781, 232416, 105193, 13326, 260422, 97334, 62338, 12313, 203624, 26851, 4101,
    29899, 55428, 23567, 240287, 242177, 78193, 72850, 158415, 26910, 63402, 152379, 280441,
    287194, 82647, 117405, 152494, 237552, 46417, 124806, 143495, 163737, 266301, 260788, 263477,
    259688, 147269, 61778, 138826, 276075, 100696, 211973, 71630, 232534, 79733, 197620, 112027,
    117452, 5166, 228355, 129916, 268544, 26764, 92853, 230277, 189234, 54860, 266661, 75485,
    158011, 2509, 72739, 112282, 79973, 175656, 199637, 37029, 232153, 12197, 32073, 55135,
    111541, 244021, 103358, 180473, 37593, 107889, 12347, 237672, 50877, 108877, 252768, 232469,
    41442, 63449, 111167, 97538, 172599, 197611, 103498, 222983, 97601, 97659, 94710, 83872,
    241637, 23694, 124857, 228302, 129194, 83381, 64072, 64171, 231544, 291892, 296062, 310141,
    32129, 208706, 181083, 129487, 289105, 314209, 164130, 205155, 139249, 316052, 291670, 316064,
    186211, 261788, 23793, 269528, 219916, 179401, 287335, 182437, 207483, 81332, 64786, 132466,
    242465, 132494, 5386, 249323, 132537, 314697, 152816, 132572, 98231, 263952, 206835, 275892,
    261945, 132670, 303864, 304368, 139456, 305238, 65156, 296542, 286610, 98472, 181198, 132698,
    65174, 316081, 139518, 316109, 148096, 316116, 291471, 250138, 200469, 23917, 254430, 283607,
    87887, 292634, 292690, 15034, 309899, 264218, 42572, 200662, 233161, 73405, 172845, 182636,
    81415, 246599, 253716, 125483, 308662, 160006, 240663, 73447, 225835, 287757, 250284, 284748,
    276028]
private theorem eq28c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -1, 2) (1, 1, 0)
  c28c0 = m28c0 := by decide +kernel
private noncomputable def c28c450 : List Nat :=
  [284593, 157107, 233286, 160192, 206248, 37914, 172917, 303685, 316138, 112843, 306867, 267047,
    135890, 316156, 262053, 6047, 6071, 6108, 286129, 246724, 314254, 278394, 279634, 311017,
    240334, 298141, 73629, 316169, 129745, 302360, 305434, 286159, 209526, 254703, 316190, 316196,
    15769, 281997, 176879, 50442, 239991, 241063, 6707, 250531, 201108, 316219, 215267, 274926,
    256757, 316236, 180514, 316253, 148766, 286804, 16076, 187166, 170515, 174329, 153291, 173096,
    316015, 133748, 246908, 282052, 67228, 153347, 316257, 149060, 88935, 38119, 16408, 226510,
    67325, 265812, 67400, 7157, 67476, 315699, 118856, 216770, 90393, 316274, 92199, 79544,
    309710, 316298, 278903, 278918, 299184, 315902, 315917, 90533, 285926, 229065, 180568, 316307,
    241805, 162348, 315167, 106821, 18576, 286058, 247601, 298987, 281300, 262972, 202654, 316326,
    300205, 313471, 35411, 210704, 178243, 295987, 78991, 106986, 46868, 135004, 188206, 69227,
    316340, 81755, 181575, 79011, 212924, 285746, 252399, 38635, 316357, 180138, 104019, 251649,
    316377, 185500, 309241, 25079, 303487, 222576, 46983, 293919, 19741, 94349, 279075, 247886,
    298871, 241678, 253817, 203061, 154311, 47042, 315950, 128160, 100174, 74510]
private theorem eq28c450 : m28c0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -1, 2) (1, 1,
  0) c28c450 = m28 := by decide +kernel
private theorem eq28 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -1, 2) (1, 1, 0)
  (c28c0 ++ c28c450) = m28 := (fastChain eq28c0 eq28c450)
private noncomputable def c29 : List Nat :=
  [74556, 25271, 32257, 25534, 76701, 59106, 28336, 228180, 203207, 49469, 219207, 27435, 150906,
    118190, 102545, 20719, 51685, 50751, 266590, 8430, 240406, 163121, 171833, 633, 49478, 27356,
    51939, 110295, 70816, 3100, 245983, 101687, 222676, 240805, 118212, 77819, 49557, 50827,
    35668, 243900, 59273, 223008, 116334, 9955, 74826, 82946, 47616, 171940, 82240, 59605, 102674,
    157593, 283150, 82961, 95211, 60062, 91373, 39578, 116227, 25685, 1177, 123111, 91493, 82275,
    71117, 246003, 276681, 91197, 36658, 45922, 9732, 92429, 310102, 21306, 230828, 166525, 38786,
    10216, 20385, 110356, 70752, 29431, 212095, 100596, 110190, 178961, 248668, 221680, 151435,
    82008, 9943, 93046, 118245, 9141, 102743, 206511, 60411, 165722, 248345, 21849, 146093, 50065,
    184164, 145388, 116318, 107576, 208122, 146710, 40418, 1759, 104636, 26154, 268532, 10914,
    197563, 53230, 124245, 75275, 146023, 240221, 191436, 77096, 136077, 284785, 224437, 122487,
    206036, 219556, 131429, 54589, 155271, 40222, 55788, 224372, 100799, 157943, 132058, 142276,
    53994, 276781, 72189, 179050, 107731, 93783, 12860, 152721, 28528, 59996, 27660, 39866, 28580,
    142866, 60493, 22962, 35303, 141473, 61036, 173911, 96239, 46114, 82496, 172434, 179271,
    35341, 54741, 111426, 167228, 120722, 228429, 30336, 41699, 55215, 32966, 40659, 40699, 62375,
    63328, 26828, 72153, 204898, 80771, 12445, 12482, 30554, 244776, 111815, 13531, 47694, 158696,
    80025, 152572, 158747, 22057, 63647, 86793, 208255, 50337, 203664, 83363, 300547, 296484,
    92545, 192751, 82492, 254052, 63737, 30270, 13069, 240571, 165766, 124910, 53736, 180996,
    111482, 185873, 13201, 86031, 230482, 188459, 180961, 105066, 158057, 244002, 41666, 48904,
    277354, 97210, 32055, 221647, 193362, 111579, 248369, 83725, 131889, 22635, 77621, 87338,
    107682, 266705, 224842, 278152, 37613, 147122, 21970, 112389, 2876, 193515, 147182, 175352,
    207424, 168425, 111730, 4404, 193272, 83290, 219494, 169109, 283247, 156714, 175750, 151772,
    208345, 152622, 86103, 62911, 12836, 49654, 47816, 13773, 306292, 137371, 139282, 64316,
    315955, 200069, 186226, 64745, 302298, 78398, 157031, 152849, 167488, 200357, 132613, 316394,
    257890, 268111, 14845, 108244, 301698, 159661, 176417, 190070, 182539, 209108, 159776, 268869,
    305322, 291958, 91895, 316407, 159931, 228492, 36262, 257230, 280755, 5908, 268698, 222994,
    139783, 194792, 170307, 181250, 186823, 297064, 42806, 186842, 310299, 194941, 287798, 304641,
    43299, 229840, 274814, 201018, 24429, 39055, 262206, 269927, 315867, 88830, 94073, 226400,
    315309, 275093, 266417, 240766, 7097, 312288, 310800, 275189, 316421, 273980, 101885, 247453,
    183972, 217859, 58316, 316437, 253489, 179970, 305840, 38549, 313443, 128859, 202629, 123388,
    90706, 244301, 178231, 227575, 150148, 316452, 279401, 107117, 150330, 315748, 267933, 35054,
    19602, 99915, 183454, 101594, 153862, 196865, 263097, 295879, 58745, 315687, 19898, 19919,
    150717, 150738, 206973, 20034, 273741]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -1, 4) (1, 1, 0) c29
  = m29 := by decide +kernel
private noncomputable def c30 : List Nat := [8085]
private theorem eq30 : m29 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -1, 8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [51544, 20084, 74542, 96, 27322, 28358, 213935, 138011, 35120, 25496, 144393, 49934, 206324,
    509, 48035, 100211, 116012, 8436, 20627, 269, 45728, 51165, 211189, 212071, 154554, 71004,
    70126, 104141, 108743, 8936, 71045, 273752, 25580, 110287, 1327, 198749, 110254, 110018,
    39658, 102699, 79847, 74636, 116143, 167294, 32706, 109836, 8485, 244572, 85278, 198719,
    102727, 282535, 100312, 108791, 231288, 302947, 20748, 74815, 92398, 36600, 21398, 118163,
    38900, 110153, 237582, 206005, 214280, 33345, 26242, 229329, 203586, 86083, 51056, 55614,
    32561, 9541, 109961, 198624, 48061, 70704, 1638, 25975, 74736, 84859, 167172, 91260, 165734,
    138533, 155177, 242018, 163519, 197099, 185742, 228901, 35993, 208460, 13117, 138031, 137949,
    269297, 230946, 105048, 141584, 12267, 26813, 23547, 280386, 152272, 143103, 283543, 111870,
    147228, 298638, 83865, 22840, 179202, 79484, 146582, 63655, 37770, 23717, 259156, 105494,
    164079, 87456, 239538, 218761, 315778, 236218, 274404, 137458, 167458, 152809, 313976, 292718,
    313991, 159699, 308596, 103711, 176524, 87991, 94804, 309529, 254637, 312909, 301139, 204396,
    316479, 265716, 197807, 207586, 170611, 267278, 113551, 79803, 18108, 227310, 103832, 253740,
    188133, 24902, 39123, 150721, 228839, 256346]
private theorem eq31 : m29 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -3, 8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat := [8085]
private theorem eq32 : m29 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, -1, 8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat := [8085]
private theorem eq33 : m29 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, -3, 8) (1, 1, 0) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 30 m33 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [74542, 74556, 115845, 27322, 138011, 49820, 25534, 49934, 206324, 236044, 51165, 76701, 228180,
    49469, 509, 20627, 70456, 50751, 70126, 266590, 8436, 31885, 29072, 240406, 211197, 25580,
    144393, 49478, 102572, 75840, 306320, 70297, 192691, 171833, 79645, 145580, 731, 277759,
    52061, 8936, 123875, 48589, 39658, 104141, 25935, 102674, 71117, 110018, 243900, 3117, 171844,
    71004, 47741, 283150, 35670, 85278, 74636, 9943, 1327, 100596, 138229, 137781, 79847, 154554,
    59996, 92398, 222676, 123111, 21398, 231436, 193259, 84783, 38900, 282535, 110254, 91197,
    102699, 20748, 109961, 141249, 9955, 70782, 1167, 74736, 206511, 82275, 9728, 198749, 230828,
    100288, 47646, 51939, 244572, 22158, 116334, 49557, 110011, 116143, 59619, 38891, 9565, 92429,
    246003, 248669, 241921, 110287, 74815, 192758, 9541, 163271, 240805, 118245, 9090, 108791,
    60780, 21706, 165722, 248345, 151884, 302947, 224426, 129705, 53230, 75275, 154893, 33345,
    1274, 36600, 1469, 27576, 38805, 100472, 32494, 60528, 237582, 107576, 208122, 206005, 296484,
    246032, 198818, 100633, 124245, 22300, 77096, 136077, 155194, 284785, 207388, 147495, 77983,
    53633, 100334, 35993, 163428, 72838, 119253, 224860, 76083, 45922, 116318, 48061, 9004,
    145453, 165458, 83103, 167172, 138473, 87199, 60813, 1759, 11660, 192751, 197078, 239393,
    197047, 191228, 95219, 118321, 242018, 260767, 83153, 50069, 92765, 310023, 54589, 96239,
    26242, 10267, 197099, 112126, 130432, 137949, 54741, 111426, 237116, 228429, 13862, 41699,
    228993, 172573, 206428, 55215, 93733, 203586, 22635, 47511, 13388, 120574, 122163, 103466,
    138779, 100963, 158672, 193272, 136354, 86083, 22057, 93783, 51056, 101029, 5073, 55614,
    63645, 152721, 23717, 39578, 27586, 40386, 10290, 224225, 121431, 102791, 104684, 199490,
    116518, 208444, 34096, 208460, 116986, 23389, 124910, 232211, 129431, 182131, 230946, 105048,
    111482, 13197, 230482, 105066, 116636, 158057, 41666, 100905, 33828, 2686, 55965, 221647,
    144677, 40659, 83725, 111071, 26813, 23547, 280386, 78159, 26828, 77621, 204328, 163938,
    50082, 37613, 168189, 21970, 117320, 100949, 117351, 213730, 12444, 108019, 240946, 4404,
    143103, 137358, 158696, 11498, 147228, 298638, 33011, 27928, 168872, 154760, 37724, 46476,
    83865, 151772, 158747, 158828, 231505, 12680, 185526, 152622, 62911, 79484, 32101, 130886,
    49654, 47816, 37770, 208255, 12890, 50337, 146685, 259156, 203484, 13773, 81209, 94258,
    137371, 87456, 158935, 303582, 239538, 164127, 218761, 315778, 266780, 293093, 50357, 78398,
    108137, 137458, 167458, 200298, 313976, 310771, 313991, 132613, 147998, 148040, 65337, 108244,
    314030, 106327, 103711, 179539, 169992, 316407, 176524, 159960, 228492, 87991, 272598, 238171,
    258938, 133135, 164485, 81458, 225941, 66255, 254637, 312909, 75678, 310299, 133339, 269737,
    137609, 259789, 42941, 6338, 6366, 24286, 126012, 197807, 113271, 177057, 250547, 43473,
    298200, 286782, 257508, 302420, 130952, 295807, 119389, 113420, 316491, 6878, 135917, 246867,
    160578, 275016, 315867, 170611, 260843, 226400, 267278, 281003, 275189, 202273, 202314, 98967,
    106681, 162054, 189654, 79803, 217859, 227310, 103832, 253489, 31487, 247496, 296438, 300183,
    309287, 298584, 38549, 314145, 99434, 115268, 196050, 284967, 216021, 188133, 270855, 222567,
    127668, 270892, 255904, 309776, 275658, 279401, 245776, 58810, 19919, 20034, 273737, 256346]
private theorem eq34 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -3, 4) (1, 1, 0) c34
  = m34 := by decide +kernel
private noncomputable def c35 : List Nat :=
  [51544, 20084, 96, 28336, 32257, 213935, 116012, 25496, 35120, 74591, 118190, 633, 28358, 45728,
    27352, 253912, 50827, 110153, 273752, 100312, 185614, 36457, 20385, 108743, 32409, 8485,
    198624, 93046, 70816, 9388, 167294, 21849, 157943, 47144, 245983, 52784, 110295, 27660, 3100,
    25685, 49968, 310102, 146710, 85688, 240424, 120679, 96115, 155271, 172434, 199820, 12860,
    70752, 31915, 39866, 82946, 171940, 1638, 21270, 91489, 110182, 102743, 231288, 142866, 83104,
    91260, 191436, 193459, 11083, 61036, 10625, 10216, 185742, 228901, 35341, 53736, 141584,
    13354, 80025, 111978, 37749, 146582, 152690, 30624, 61842, 315955, 302298, 152809, 308559,
    302314, 159776, 315818, 36262, 249654, 139783, 194792, 88281, 223745, 56351, 301139, 316479,
    201018, 250767, 313296, 266417, 101885, 18108, 253740, 58316, 179970, 251454, 178239, 24902,
    273403]
private theorem eq35 : m34 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -5, 8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [51544, 20084, 96, 35144, 32257, 213935, 35546, 75813, 91120, 116012, 192611, 20447, 217088,
    28358, 74591, 102640, 27352, 59054, 20385, 217119, 123608, 185600, 36457, 36493, 273752,
    35511, 154332, 74659, 79263, 198624, 93046, 168280, 32409, 211914, 167294, 169512, 53586, 281,
    8485, 245983, 27660, 50922, 141227, 93005, 181593, 86122, 199029, 145767, 240424, 30157,
    36941, 85986, 199820, 95387, 47144, 157558, 82946, 70816, 1640, 21272, 110182, 142866, 131257,
    83104, 40411, 85688, 91260, 194157, 191426, 120679, 185742, 179238, 71496, 278090, 103143,
    289040, 242044, 81035, 13354, 105366, 80025, 292563, 12703, 87355, 169660, 163768, 111978,
    108655, 37749, 55595, 30624, 61842, 14165, 315955, 132407, 292911, 290876, 105975, 200340,
    24006, 87891, 252820, 315818, 250253, 88040, 56206, 223745, 56351, 301139, 313530, 280099,
    286175, 250767, 78637, 88987, 260006, 228593, 252248, 253740, 251454, 50700, 24902, 180034,
    273403, 69775]
private theorem eq36 : m34 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -7, 8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [8085]
private theorem eq37 : m34 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, -5, 8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [51544, 20084, 38698, 20216, 240043, 207118, 35144, 25353, 219207, 136948, 91120, 35120, 20447,
    74591, 116004, 217088, 8753, 594, 633, 123608, 50827, 108745, 74659, 183671, 35511, 59055,
    185614, 153973, 85461, 9388, 181593, 145272, 1511, 29431, 198625, 168280, 1640, 36493, 93005,
    32409, 185696, 166626, 308518, 86122, 40411, 40418, 180650, 53586, 158240, 95387, 110356,
    157558, 27395, 21372, 52468, 25685, 50922, 82240, 168778, 145631, 60393, 224256, 258758,
    214257, 60524, 131257, 138515, 274202, 191436, 80633, 10625, 247998, 129930, 213572, 143620,
    199566, 189824, 53994, 105175, 181031, 3977, 81035, 83207, 105366, 197671, 292563, 104927,
    22840, 12703, 87355, 208398, 63006, 14165, 159389, 176158, 290876, 200340, 275755, 174082,
    24006, 87891, 301245, 153039, 88040, 314357, 142436, 280099, 137866, 269209, 18108, 58316,
    316496]
private theorem eq38 : m34 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, -7, 8) (1, 1, 0) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 18 30 m38 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat := [8085]
private theorem eq39 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, -1, 4) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat := [8085]
private theorem eq40 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, -3, 4) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R03.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,3,4) (1,1,0) R03.union m1 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,1,4) (1,1,0) R03.union m1 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq3
    sp3
private theorem done5 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,7,8) (1,1,0) R03.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,5,8) (1,1,0) R03.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,7,8) (1,1,0) R03.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,5,8) (1,1,0) R03.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq8
    sp8
private theorem done4 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,3,4) (1,1,0) R03.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,3,8) (1,1,0) R03.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,1,8) (1,1,0) R03.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,3,8) (1,1,0) R03.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,1,8) (1,1,0) R03.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq13
    sp13
private theorem done9 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,1,4) (1,1,0) R03.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,1,2) (1,1,0) R03.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,-1,4) (1,1,0) R03.union m14 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,-3,4) (1,1,0) R03.union m14 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq16
    sp16
private theorem done18 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,-1,8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,-3,8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,-1,8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,-3,8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,-1,4) (1,1,0) R03.union m14 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,-5,8) (1,1,0) R03.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,-7,8) (1,1,0) R03.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,-5,8) (1,1,0) R03.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,-7,8) (1,1,0) R03.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq26
    sp26
private theorem done22 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,-3,4) (1,1,0) R03.union m14 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,-1,2) (1,1,0) R03.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done27 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,1,2) (1,1,0) R03.union m0 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq27
    sp27
private theorem done30 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,-1,8) (1,1,0) R03.union m29 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,-3,8) (1,1,0) R03.union m29 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,-1,8) (1,1,0) R03.union m29 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,-3,8) (1,1,0) R03.union m29 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq33
    sp33
private theorem done29 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,-1,4) (1,1,0) R03.union m28 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq29 done30 done31
    done32 done33
private theorem done35 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,-5,8) (1,1,0) R03.union m34 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,-7,8) (1,1,0) R03.union m34 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,-5,8) (1,1,0) R03.union m34 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq37
    sp37
private theorem done38 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,-7,8) (1,1,0) R03.union m34 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq38
    sp38
private theorem done34 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,-3,4) (1,1,0) R03.union m28 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq34 done35 done36
    done37 done38
private theorem done39 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,-1,4) (1,1,0) R03.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,-3,4) (1,1,0) R03.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq40
    sp40
private theorem done28 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,-1,2) (1,1,0) R03.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done34
    done39 done40
private theorem done0 : Certified 17 29 dirs17 dirs29 (1,2,4) (0,0,1) (1,1,0) R03.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done28

theorem complete : Certified 17 29 dirs17 dirs29 (1,2,4) (0,0,1) (1,1,0) R03.union 0 :=
  done0

end Sun273568.Quad.Geo3.R03.PosZ
