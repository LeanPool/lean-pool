/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R09Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R09Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R09.NegY
/-- Packed bitset 0 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask0 : Nat := sunMask% [
  "4fff0111fb11fffa5f22fa2f31fb1f0ffe03f7ff5fffffff55ff5510fa0101fa4922ff2790fa0f00fa4900",
  "fa4ff4fe45c4ff4704fa01f0faf1f0fa11115f591913115f775f391f1f55575f11935ffb9b997f5f5575f7",
  "5751f31111f31fbbbbbf31131111131f11135ff55755555755159311199b31f51311117f11ffffff1f335f",
  "999b9f11f39f111393fff31975df555f575f91f3f1911319333337111f9f11173991135ff55f555557d595",
  "1391d5d775f11311fc4f45fd5755ff6f5fff6e6ffd575fff4657ff575dffce47fd5755fff665fd464fff77",
  "77fc4f45fc464dfd575ffffffffc564dfcc655fece65fcf655f04f1fff5b1fff6a5ff84a0ff15b1ff04a0f",
  "f37b9ff55f5ff55f5ff0fa0fff4a0ffa6f2ff26afff44e4ff1fafff44f4ff46e4ff44a0fffce2ff15b1f46",
  "6f4fffdfdf4f665ff64f4fdfffff46c64ff7575f674eff57775fc6f64fffffff6e667ff6464f464e4f6f66",
  "fff64e6f56464fcefecf46c66ff7465f005f011ff711fff67fffffff19171f1f0603f3f71f676e67ffffff",
  "00f62101060b2a3f2704060120060b12074ff44645446f454f464da2a623f00651826f411113111f225fff",
  "ffff5557ff104223f35359ffffff55575d00fff1898a89g18/22267fff4645444645040201008325f002f1",
  "11ff19fb13111f735f555fff11931f3337b7f7577d755fd5f7f77711f735bbbbbb3333371193ff111f9911",
  "135ff55755555755ffffff5193b1fffffff26f23f37f33ff667ff27e2ff377bff2f6a3f3773bf76ef7g13/",
  "3e7fbf26627fefeabff662bf266fff66667f6f667f66723fffffff66f77g120/62ff093f1f192f225f230a",
  "1fbbfb9ffffffff31b19f74e4f77f77f62f209ffffff22222f66464d228209f2025ff64fdd66ef4d2f0209",
  "228229f6465d464ff777ffff4f66ff444eff5557ff4446f7f757g14/ccf6ff4d46ffeeeeff4446ff6447ff",
  "6446fffcceff4446ff4446f764c6f7f446f7804f01dddfdd8faadf333b3f1f1b5f001a03f31b19676e6755",
  "5f55c4fe45210af9ffffff222aa3644ecd008a4ff77ff7ffffff3f3bf300fa25f00b11484f81511b11df33",
  "7f400a0ffffffff0f203f31399654e45555755c0fa017f02096a2f27400201406209f113fff446f55f5755",
  "4402f166e665ff031f01cf011953130f625f016a4f11533f11531ff7575d65fe555f575505f2011153192b",
  "622701470341463f23627ff766675f575d0542250fc225f1c211006f8f93339f4f667f006a0fffffff0022",
  "0fffffff65ee4fffffff00f21f41220f22222f00f20f00220f08a24ffceecfddffdf05222f64e66ff02f3f",
  "f4ff6f3f33b32f72ff889aaf11133ff99aabf31339655ef755f77d00f23103932922f2f7f2322700122900",
  "126ff456e5445665641221f296f1f1133d456ffd113f910f2f5f0f2e0f133f1f456ff7ffffff777f5555f7",
  "55f3f2332f22f9a3f32f0122f111262945664fff6645c566fdf722f501a22ff12315804f83333333afaaff",
  "004f0f11135f002203g12/dfdfff00ff0309220b222327000603ffffff0f8f5fffffff4446f79d9b9b0082",
  "27f446fff46f6df13f19ffa25ff02a0ff1ff1ff133fbf3f319f56e4df5f75ff2f22bf13319f2222ff2222b",
  "ff2289f022cff5775df566cdf42209f0a2a9f0f219226f231113bf0f2eff009affffffff0c0f2ffffffff5",
  "4e675557f70ff223898aab22a2f74002f710022b04026ff4476f444f678c8aebfffffffc8abbg120/9ddf9",
  "fbffbbfffbbdf9f9b9fdfdfdf9d9b9fff9fdffddfdfdddfdf9ffb9f9f9b9fffbbbf9d9b9f9d9bbf9d9bdff",
  "fffffdfffdfdfffdfdfdffffd9b9g121/044fff9153511f225f889f8f11f33ffffffff31319ffffff55775",
  "510f201014209ffffff000285ffffff00026fffffff4446450402011282f1f02ff1ffffff119b535f2a5f9",
  "88fdg15/5bd9774e4d5f5fd518fffd110a49322ef7f00b41362a6b100a4ff64e45544e5595fb5df08af1f0",
  "0a51cecfdddddffdefffdfdddfdffddfffcdcedfffdfddedceddffffffccfffddddfddeeeeffcdcefdeeee",
  "ffeeeefffeceddcccedddcceffcccffdfffffff5df5ff55755ff7ffff55f5ffffffff55757fffffff7dff5",
  "fd57d5f5ff55f5575dff777ff7777ff5575ffffffff55755f77f77f55f55f5d7f5fd5f5d006f055133533f",
  "a37f666f6f11331f446747f7f77d656f4555f75522f32301230926a32720a30511331900234fff67654477",
  "4526232300f361ff6755"]

/-- Packed bitset 1 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask1 : Nat := sunMask% [
  "fff0111fb11fffa5f22fa2f11fb1f0ffa03f7ff5dffffff55ff5500fa0101fa0922ff2700fa0f00fa0900f",
  "a4ff4fe4544fe4504fa01f0faf1f0fa11115f111113115f775f111b1f55575f11131ffb9b997f5f5555f75",
  "511f31111f31fbbbbbf11131111131f11135ff55755555755151311119331f11311115f11ffffff1f335f9",
  "99b9f11f31f111313fff319755f555f575f11f3f1111319333337111f1f11131911135ff55755555755151",
  "31155d775f11311fc4f45fd5755ff6f5ffe6e6ffd575fff4647ff575dfd4e45fd5755fff645fd464dff777",
  "7fc4f45fc464dfd575ffffffffc4645fc4645fcc665fcf655f04f0fff5b1fff6a5ff04a0ff15b1ff04a0ff",
  "35b1ff55f5ff55f5ff0fa0fff4a0ff26f2ff26afff44e4ff0fafff44e4ff44e4ff44a0fffca2ff15b1f464",
  "f4fdfdfdf4f665ff64e4fdfdfdf46464ff7575f674eff57575f46f64fffffff66666ff6464f46464f6f66f",
  "ff6464f46464fcefecf46c66ff6465f004f011ff711fff67fffffff11171f0f0603f3f71f676e67ffffff0",
  "0f601010609222f2700060100060900064ff44645444f454f464522a623f00611004f011113110f225ffff",
  "fff5557ff000203f31319ffffff55575500fff1898a89g18/22226fff4645444645040201008221f002f11",
  "1ff11f113111f335f555fff11131f333333f7575d755f5577777711f311bbbbbb3333371113ff111f19111",
  "35ff55755555755ffffff119331fffffff26f23f37733ff667ff26e2ff3773ff2f623f3773bf76e67g13/3",
  "66fbf26627faeeabff662bf266fff66667f6f667f66623fffffff66f77g120/22ff093f1f192f225f220a0",
  "fbbfb9ffffffff31319f74e4d77777f22f209ffffff22222f66464d220209f2024ff64f4d664f4d2f02092",
  "28229f6465d444ff77777f74f66ff444eff5557ff4446f7f757g14/44f6f74546ffeeeeff4446ff4446ff4",
  "446fffcceff4446ff4446f744c6f7f446f7004f01dddfdd8faadf333b3f1f1b1f000a03f31b19676e67555",
  "f5544fe45010af9ffffff222a23444e4d000a4ff77f77ffffff373bf300fa21f00a11404f015113115f335",
  "f400a0ffffffff0f203f31319654e4555575540f2014f0209622f27400201400209f113fff446f55f57554",
  "402f144c665ff021f014f011153110f625f014a0f11531f11531ff7575d65fe455f575501f201115319236",
  "22701420101420f23626ff766675f57550542010fc221f14211006f0f11331f4f665f002a0fffffff00220",
  "fffffff656e4fffffff00f20f01220f22222f00f20f00220f00224ffceecfddffdf04220f44e66ff02f1ff",
  "4ff6f3f33332f327f889aaf11133ff89aabf31339655ef555f77500f22101122922f2f7f23223001229001",
  "26ff45665445665041221f092f1f11331456ff5113f110f2f5f0f2a0f113f1f456ff7ffffff757f5555775",
  "5f3f2230f22f923f2270122f101220945664fff66454566f5f522f101a22ff12211004f03333333afaaff0",
  "00f0f11131f000203g12/dddfdf00ff0301020b222227000203ffffff0f0f4fffffff4446f79d9b9b00822",
  "3f446fff46f4df13f19ff225ff02a0ff1ff1ff133fbf3f319f56e4df5775df2f22bf13319f2222ff2222bf",
  "f2209f0224ff5775df4664df42209f0a229f0f219226f2311133f0f227f000affffffff000f2ffffffff54",
  "e675557770ff223898aab2222f70002f300022b00026ff4466f444f678c8aabfffffff88abbg120/9ddf9f",
  "bfbbbfffbbdf9d9b9fdddfdf9d9b9fff9b9ffddfdfdddfdf9dfb9f9d9b9fbfbbbf9d9b9f9d9b9f9d9bdfff",
  "ffffdddfdfdddfdfdddffffd9b9g121/004fff1113110f225f888f8f11f31ffffffff31319ffffff555755",
  "00f201010209ffffff000201ffffff00024fffffff4446450402010082f1f00ff1ffffff111b511f2a5f98",
  "8fcg15/1b59754e455f5f5510fff1110a49322af7f00a41322a6b100a4ff44e45544e4515fb51f08af1f00",
  "a51cccfdddddfddcfeedfdddfdfdddfdfcccedfffdfddedceddffffffccfedddddfddeeeeffccceddeeeef",
  "feeeefffcceddccceddccceddcccefdfffffff55f5ff55755ff77fff55f5ffffffff55757fffffff55ff5f",
  "55755f5f755f5575df7777ff7777ff5575ffffffff55755f77777f55755f5d775f55755006f011133112f2",
  "37f666f6f11331f446747f7775d656f4555775522f32301230922232700230111331900234fff674544674",
  "526232300f321ff6755"]

/-- Packed bitset 2 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask2 : Nat := sunMask% [
  "ffff5g11/dffffeffffff5fffff5fffffdg24/bfffffffffbfffffe7g11/5dfffffffffb5ffffffbfffbf9",
  "g132/dff7ffdfffff9ff3ff9ff3fffff3fbfffffffff7ffdff3g11/7g32/bff7ffdff7fdffffffff6f7fff",
  "f75fff6fffff7f7fff7g11/77dfffefffff775g10/7efff77ffffff7fffefeg22/65g10/6ffff6f1fffff1",
  "fff6e5fff4fffff5b1fff6a2fff7b9fffffffffdfdfffff1fffffffffefafffffffff6f6fffffffff5f5g1",
  "1/cfffff3fff7b3fff6f5fffffdfefef5g15/d75fff77dfef4fffff777g13/eff6g24/6fffffffeffecfff",
  "ff7fff667fffdf999fff19g16/9fff17ffffffffef6f6g13/affebbefffafffff19g14/c64dg12/bff77bf",
  "f6g257/eefffffeg11/eg10/eg20/bffeeg174/bfbfbf3befefffef6f7ffffbg10/3bbbffff6g10/77ffff",
  "fffef23afffff7g25/affbeffff7ffff6f7g13/cf77ffffffffdff7ffcf57ffff57g20/eff7ffeg25/dfff",
  "ffffffcg14/7g124/cf9dffbfd9df77ffdffe7g10/20fff5fddff6f6ffff77fdffbffffffabef2fbffffff",
  "fff6g21/cff2fffff77fffffffffef3bffff7bffffffcf6f6fff7f3fdf7f1fff7fddffff7dff7f7fdfff5f",
  "ffffbbff6fbfffffffff7f3fffffffff6f6fffffffcfff6fffffffffef19ffffdffff7dffff7g17/75g28/",
  "7fffff7ffffff5fffff7g11/dg16/77fffff7g19/effeffff5ffffffeffff5fffffdffffffffdffffffeff",
  "fffeg25/defdfffffffffefffffffdff7ffdff6fff9fbfffffff7fcfeeff9f3fbfdf6g13/7fffff7ffffbb",
  "faffaffefffbfbfffffff7e7fffffffff6e7g10/aff9fffffffff7fff6f9bffffffffeeffffffff9f97df9",
  "f228g15/dg12/afbffabag31/9ffbdfffffffff66fffffffdfffff9g21/bfffffff9g15/bfffffbfbfffef",
  "ffffbfffffeg13/dfffffffffefffffffdfffffdg242/dg13/dfdfffffdfdfffff9bg10/dfffffffdffffb",
  "g10/bbbfffffffffbg21/dfffffdg133/4ffffff77dffffffffdfeffff77fffffffff77g11/77dffffffff",
  "f6eg37/efff6fffffffff6ffdffffffffbf5bffffffffcg17/5fd9ffffffff5ffdg10/eg11/59ff6f6ffff",
  "fffff5f5dg17/dff3f79ffdfdfdfffffefffdg13/cfffdfffdffdffcffdffffffdg11/efefffdg20/effff",
  "ffffdffeg24/ddff7g17/dfdfffffffffdffdg44/dffdg17/dff7fdfffff3ddfff5fffff7fefff6fffff3f",
  "cfff4ffffffdefff7dffff5dffffffbfffefffffbg11/3g11/6dffffffafff6fdfff7dffff5d"]

/-- Packed bitset 3 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask3 : Nat := sunMask% [
  "g16/dg11/dfffff5g30/bg16/7g11/5dg10/5g148/7ffffffffdfffffbffbg17/7ffdff3g47/7ffdff7fdf",
  "fffffff7g11/7fffff7g17/77ffffefffff77dg10/7fffff7g12/eg22/7dg10/6ffff6f1fffff5fff6e5ff",
  "f4fffff5fffff6f2fff7bg18/1fffffffffeg23/7f5g11/cfffff3fff7fffff6f5fffffdfffff7g15/df5f",
  "ff77ffef4fffff777g13/eff7g32/efffcg15/dfdfffff1g31/ef6f7g13/afffffefffefffff5g15/ef4g1",
  "7/7g312/bg188/efffff7f7g23/7g10/77fffffffff67ffffff7g29/effff7ffff6g17/77g16/dfffff57g",
  "23/7g53/7g124/cf9dffbfd9df77ffdffe7g10/a1fff7fffff6f7ffff77fdffbfffffffbff3g33/cff2fff",
  "ff77fffffffffef3fffff7bffffffcf6f6fff7f7fff7fbfff7ffdfffffdff7f7fdfff5ffffffbff6g23/ef",
  "efffffffcfff6fffffffffeffbffffdfffffdffff7g18/5g34/7ffffff5fffff7g11/dg17/7g45/5g77/7f",
  "ffffefffbfbg17/7fffff6g13/7fffff7fffffbfbg19/7g11/6f7g27/6fdfffffffffefffffffffdfdfdff",
  "f2adg15/dg12/afbg36/9ffbdfffffffffeefffffffdg27/bfffffff9g15/bfffffbfbfffeg35/efffffff",
  "dg248/dg13/dfdfffffdfdfffff9g11/dfffffffdffffbg10/bbg10/bg21/dfffffdg133/7fffffff7g17/",
  "7g10/7g23/6g38/efff7g33/cg17/5g11/5g29/7g35/3fffffffffdfffffffffdg21/dffdffcffdffffffd",
  "g11/efefffdg29/dffeg24/ddff7g17/dfdfffffffffdffdg47/dg17/dg10/3dffff5fffff7fefffffffff",
  "7fefff4ffffffdefff7fffff5dffffffbg21/3g11/6fffffffafff6fdffffdffffff"]

/-- Packed bitset 4 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask4 : Nat := sunMask% [
  "g21/eg59/eg13/dfffffffffbg11/bg137/7ffffffffbff3ffbff3g20/dff3g47/7ffdff7fdffffffff7ff",
  "fffffdfff6fffff7g17/7fffffefffff7fdg11/eg15/efeg23/dg10/effff6f1fffff1fff6e5fff4ffffff",
  "bffff6fefff7bg18/1fffffffffefeg21/5fdg11/cfffff3fff7fffff6f7fffffdfefef5g21/77ffefcfff",
  "ff777g13/eff6g32/effecg15/dfddffff1dg16/bg15/6f7g17/bfffffefffff5dg14/ce4dg16/7g262/ef",
  "ffffeg47/eg182/efefffff7f7g15/7fffffff7g19/ef67ffffff7g25/efffeffff7ffff6g17/77g14/efd",
  "7ffff57g20/efffffeg25/dfffffffffeg14/7g126/9dffbfdddf77ffdffe7g10/20fff7fffff6f6ffffff",
  "fdffbffffffafff3g33/cff2fffff77g11/3fffff7fffffffcf6f6fff7f3fff7fbg11/7fff7f7fdfff5fff",
  "ffbfff7g23/efefffffffcfff6fffffffffeg13/dffff7g17/75g34/7ffffffdfffff7g11/dg17/7g45/5g",
  "14/dg38/dffdg17/dff7fffffffff9fbg15/bf3fbfff7g13/7g11/bfafffffeg13/7f7fffffffff7f7g27/",
  "6g11/efffffffffbfb7g22/dg51/9ffbdg18/dg27/bg23/bg11/eg11/eg23/efffffffdg248/dg13/dfdg1",
  "3/9bg10/dfffffffdffffbg10/bbg10/bg21/dfffffdg159/7fffffffff77g11/77g49/efff7fffffffff6",
  "g11/bg11/cg17/5g11/5g29/eg11/5g23/3g15/efffdg21/dffffffffdg18/efefffdg20/effffffffdffe",
  "g24/ddff7g29/dffdg44/dffdg17/dff7fffffff3ddfff5fffff7fefffffffff3fefff4fffffffefff7fff",
  "ff7fffffffbfffeg17/3g11/6dffffffafff6fdfff7dffffff"]

/-- Packed bitset 5 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask5 : Nat := sunMask% [
  "g21/eg53/bg19/dfffffffffbg11/bg137/7ffffffffbff3ff9ffbg20/dff3g11/7g35/7ffdffffdffffff",
  "ff6fffffffdfff6fffff7fffff7g11/7fdfffefffff7fdg27/efeg23/dg15/6f9fffff9fff6g11/7bbfff6",
  "fafff7b9fffffffffdfffffff9fffffffffeg23/7fdg11/cfffffffff7bbfff6f7fffffdfffff5g21/77df",
  "efcfffff777g13/eg27/efffffffefffcfffff7fff6f7fffdf9d9fffddg16/bfff9fffffffffefefeg13/e",
  "ffeffefffefffffddg14/eecdg285/eg11/eg35/eg184/efffff7f7g23/7g19/ef67efffff7g25/efffeff",
  "ff7ffff6f7g15/77g14/cfdfffff57g20/eff7ffeg35/eg139/cf9dffbfddffffffdffeg11/aafffffffff",
  "efefffffffdffbg44/cffag18/3fffff7fffffffcfff6fffffbfdfff1fffffddffff7dffff7fdfff5g35/6",
  "fffffffcfff6g11/1g142/effff7ffffffeffff7g54/eg11/eg10/7fffffffff9g11/dffeffbfffbfdg15/",
  "7fffff7ffffbbffffeffffffffbfffffffff7g10/e7g10/aff9fffffffff7fff6g11/efffffffffbfb7fff",
  "faacg15/dg12/effffabg32/9ffbdfffffffff6efffffffdg35/dg15/bg11/efffffbg29/efffffffdg248",
  "/dg13/dfdg13/9g11/dfffffffdffffbg10/bbg10/bg21/dfffffdg133/7fffffff7g27/77g11/77g10/6g",
  "38/efff7g33/cg17/5g11/5g29/6g11/7g23/3fffffffffdfffffffffdg13/cfffdfffdffdffeffdffffff",
  "dg11/efefffdg20/effffffffdffeg24/ddff7g17/dfdfffffffffdffdg65/dffffdfffff3ddfff5fffff7",
  "fefff6fffffbfcfff4ffffffdefff7dffff5dg28/3g11/6dffffffafff6fdfff7dffff5f"]

/-- Packed bitset 6 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask6 : Nat := sunMask% [
  "g16/dg17/5fffffdg41/7g11/5dg10/5ffffffbg138/dfffffdg11/9g10/bg12/dg53/dffffdffffffff6f",
  "7fffffffff7fffff7f7fff7g11/7fdfffefffff7f5g23/7fffffeg23/5g15/6f9fffffdfff6g11/7fffff6",
  "fafff7fbfffffffffdfdfffff9fffffffffeg37/cfffffffff7fffffff7fffffdfffff7g23/dfeffffffff",
  "f7g13/eg27/6fffffffefffdfffff7fffffffffdf9fffff1g31/ef6f7g13/efffffefffafffff5g15/ef4g",
  "17/7g491/bfffbfbfffffffff7f7g15/bfbfffff6g21/2fafffff7g29/efffffffffeg17/7g17/5fffff5g",
  "203/cf9dffbfd9dfffffdg15/9fffdfddffefffffffffdg47/cg21/3bffff7bffffffcfff6fffffffdfff9",
  "fffffddfffffdffff7fdfff5g11/bg23/efffffffdfffeg12/9g146/7g11/7g77/7fffff6fffbfbfffffff",
  "7fffffffff7fffff6g13/7fffff7fffffbg11/bfbfffffff7g11/6f7g13/bg13/6fdfffffffffeg15/9f2f",
  "dg15/dg17/ag33/9fffdfffffffff6ffffffffdfffffdg29/9g53/dg17/dfffffdg242/dg13/dfdg13/9g1",
  "1/dfffffffdg15/bfbfffffffffbg21/dfffffdg133/5fffffff7dg26/7g13/7dg48/efff7g23/7fffffff",
  "ffcg19/dfffffffff5ffdg22/5dff7f6g12/dg17/dff3ffdffffffdfffffffffdg13/cfffdfffdffdffcff",
  "dffffffdg11/efefffdg29/dg27/ddff7g17/dfdfffffffffdffdg47/dg17/dg10/3dffff5fffff7fefff6",
  "g18/defff7dffff5dg16/bg11/bg11/6dffffffafff6g12/d"]

/-- Packed bitset 7 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask7 : Nat := sunMask% [
  "fffff7fffffffffefffffeg43/dfffff7fffafffffefffffafffffff7fffffffffbg11/af7g122/7fbffff",
  "fffff777fffffffbff39f3f5bffffffff7fff577f5f5fbff3f5ffffff7f3377ffffff7f97ffbffbdfffff7",
  "f7ff7ddbf37ffffff7dffffffff6fffffffdfff6fdfff7g17/7fdfffefffff7fdg23/efffeedg16/eg12/e",
  "ffffeffff6f1fffdb1fff6effff4efffffb1fff6fcfff7b9fffffffffdfffffff1g11/7fff6affff4fffff",
  "faffff4fcffffe4fff4fefffff2fff7f3fff7f5fffdfdf7fff5g21/775fffffff7f777g13/7ff77g11/dff",
  "fffffff5f7f7ff7ffffffff7fff7ffff77fff5f5dbfff1dfff6g10/9f9g13/ef6f6g13/afff0fefff6faf4",
  "f4dffffffbfcfcfff464defff4def466ffff72g258/7ffeeffff7fffff77fffff6fffff7g28/6ef7g14/ef",
  "ffff77g10/67g10/7ff7g124/5dffffffff665f6f6e7g15/5f5fff7f7g19/6f666f6f46edeff65fffdffff",
  "fffffefffcdefceef6ff76fff667g15/66g10/57ffefffffff57g20/6g11/6f46ffeg13/ceff6ff6ffef4f",
  "ff6ff7f7fff6f7g122/df9dff9fd5ff77ff7fff3g10/bbfff7fff7f7f777ff777fffb17ffff1d7f3f77g14",
  "/9bfffffffdffffdd7f53ff7ff777ffbfffffff3f7fff3f6f6e5f6f7f6fff7b3f7f5f3fff5f5f7fff5f7f5",
  "f7fffffff7fff1fff7b7f6f4f6f6f6e3ffffbffff6e6fffff5f6f4a6f6fff2fffea3fffffffbffbdf6ff67",
  "ffffeffffffff2ff60fffffff6g17/6fff8ffff27ffff2cf6ff21faffafffffecfffffdf2ff2ff6ff76fff",
  "ff3g10/7f7g21/effff5fffffffff7ff7fdffffffeffffd7ff7f7ff76f76f77ffffdefffffefdffffffff5",
  "efffff7f5ff7fffffffffbfff95g12/bfff9g17/55ffffd5ffff37affffdefff6fbfffffffff7fefffcfff",
  "ff45effffdffffffefff2fffff7fff6g11/eeffffffffbf97dfffaa8g15/dfff3fff17ffff8fff23ffbf46",
  "47ffffffff8g12/6f7bfbbg16/6ffdffffffffefffff7g12/3fffff3ffff6ffffff7fffff3fffffffdfff3",
  "ffff62ffff62g10/77fffff6fdff66fffff7fdg262/dfbfffbfffffdffffb9fffffdfffffdfffffdffffbb",
  "g22/bffffffdg11/dg141/effffff77f7f667g11/7fffffffff77g13/7ffffff6g11/6f76g10/eefffffff",
  "f7ff7776f6e7fffffffff6ff7ffffffffbff7ffefffff8g17/5bffff6fffff5ff7g20/6ff7ff2bffffabff",
  "ff5ffffffff7fffbfffffff7ff2ff7ffcffdfffffdefffdfffffffffdfffefeedfffdfffffefddg16/ddef",
  "eeffffdffdg14/cedfefffddffeeg22/dfddff7fffff5g11/dfdg12/5ffdfddfffff7ffffdfffffffff7ff",
  "fffdg20/7ff7ffffffff5ff7fffff6f3d7fff5f7fef7f6f6f6fff7f3f6f6f4fffff7f6fff4d7ffffdbfff3",
  "fbfff4d6fff6f6fef5d7f7f1fafefdfff6f6dffff7daf6f6f6fff6dff6f7f"]

/-- Packed bitset 8 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask8 : Nat := sunMask% [
  "g21/eg59/eg23/bg11/bg137/7ffffffffbff3ffbffbg20/bff3g11/7g11/7g17/7ffbff7fffffffdfffff",
  "fff6fffffffdfff6fdg21/7fffffefffff7fdg27/eeg17/eg17/effff6f1fffff1fff6effffcffffffbfff",
  "fefefff7g19/5g11/7g21/5fdffffe4fffffefffffbfff7f3g123/dfddffff1dg14/9f9g15/6f6g17/bfff",
  "ff6fffff5dg14/ce4dffff4g274/eg17/eg35/eg174/7fffffffffefffffff7g15/7fffffff7g19/ef676f",
  "fff7g26/efffefffffffff677g15/66g10/57ffefffffff57g20/eg17/eg13/cefffffeffeg14/6g126/dd",
  "ff9fddff77ffffff7g10/bffff7fffff7f7g11/dfffff7fff3f7g29/dffff3g18/3fffff7fffffffefff6f",
  "ff7f3fffffbg11/7fff7f7g11/3fff7f7g21/6f6fffff5fefff6fffffffffef7g10/bdffff6g18/eg29/ef",
  "fff27fffffdffff67g10/ecfffffdffffag12/7g10/7g28/5g12/7fdg21/7fffff7g13/dg17/dff7ffffff",
  "fffbg21/bg17/7dg10/7fafffffeg15/7g11/5feffffdg10/bfffff7fff6g11/efffffffffbf97dg21/dff",
  "fbg44/effbffbg16/6ffdffffffffeg18/bg10/eg12/bg22/eeg10/7ffffffefffffefffffffdg262/dg11",
  "/dffffbg66/dg148/7ffff777g11/7fffffffff77g20/eg14/7g26/efff7fffffffff6g11/bg11/cg17/5g",
  "11/5g29/eg11/5g23/3g15/efffdg21/dffffffffdg18/efeffffffffdg18/efffddfffeg22/dfddff7g32",
  "/dffdfddg59/dff7fffffff3fffff5fffff7fefffffffff3fefffefffffffefff6fffffffbfffffbfffeg1",
  "7/3g11/6fffff7fafff6g11/7f"]

/-- Packed bitset 9 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask9 : Nat := sunMask% [
  "fffff7g15/eg43/dfffff7fffefffffefffffag17/bg11/af7g124/bg10/77fffffffbff39g17/77ffff5f",
  "bff3g12/77fffffffff7ffffffdfffff7ffff7ddbg10/dg22/dg35/dg46/eg17/effffff9g22/bg30/dg16",
  "/eg11/effffffcfffffdfffffefffffbfffffbg125/ddfffffffffeg12/9g17/eg17/ag11/cdg10/cffffe",
  "cdffffcfffffeg264/7fffeg11/7g11/7g31/7g172/7g10/67f7fff7g23/7g25/6ff6eg25/efffeg10/67g",
  "16/6g11/7g11/7g32/6ff6g20/6ff6g145/dfffff7fff7ff7g23/7ffff7g17/d7ffff7g15/bfffffffdg28",
  "/3f7fffff6fff5f6fff6fffff3g17/5fffff7fffffff7fff1fffff7fffffff6fff3g11/6fffff5fefffeg1",
  "1/7fffffffbffbff6ff6g26/6g17/6fffag16/6fffffafffffecfffffdfaffag12/bg10/7f7g39/7fdg11/",
  "dfffffffff7f77ff7g13/dg17/dg17/7g16/bg17/75fffff5ffff7ffffffdg16/7g12/dfffffdg10/bffff",
  "f7g25/bff7dg25/3fff5fffff9g36/7bffbg53/3g11/7fffff3g17/6fffff6g17/6fffffeg270/dfbfffbf",
  "ffffdg52/bffffffdg11/dg148/7ff7ff77g11/7g10/7g20/6g11/6ff6g11/eg11/77g151/eg33/ddg16/d",
  "dg30/efffddfffeg66/ddg10/dg36/7g11/dg10/3f7fffff7fff7f6fffffffff3g13/6fff4fffffffbffff",
  "fbfffcfffffff6fff5f7fff3fffffdfffff6fffff7fafffeg11/7f"]

/-- Packed bitset 10 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask10 : Nat := sunMask% [
  "fffff7g15/eg43/dfffff7fffafffffeg13/7g21/af7g135/77fffffffbff3g18/57ffff5fbff3f5ffffff",
  "ffb377ffffffffb7ffffffdfffff7ffff7dfbg10/dffffffffeg13/dg23/dfffefffffffdg27/eeg30/eff",
  "ffeffffef9fffff9fffeeffffcefffffbffffefffffffbfffffffffdfffffffdg15/eaffffcffffffeffff",
  "dfdfffffdfffffefffffefffffbg123/dfddffffdffffeg12/bg15/efeg27/efcdg10/efffcecdffffcfff",
  "ffeg264/7ffeeg11/7g11/7g28/eff7g14/eg157/5fffffffffe65f6fee7g15/dfdfffff7g19/7fe66f6fc",
  "6edffff5g19/efffefeff76fffee7g15/e6g11/7ffeffffffff7g20/6g11/6ff6g16/ceff6ff6ffefffff6",
  "ff7g130/dffdg59/dg29/dfffffdg22/3f7fff3fffee5f6fff6fffff3f7fdf3fffff7fffff5fffdf7fffff",
  "ff7fff5ffffb7fefcfef6fee3ffffbffffef6fffff5feffaef6fff6fffee7g13/6ff6g14/effeffffffff6",
  "g17/6fffeffff3ffffffff7ff2dffffafffffecfffffdfaffaff6ff7g19/7g21/effffdg14/dffffffefff",
  "fdfffffffffef7efffffffdefffffefdfffffffffefffffff5g16/9g17/bg17/5fffffdfffff7g11/6g11/",
  "7fffffcfffff4g17/2fffff7g25/bfb7g26/3fff57ffffdfffb3ffffdfdfffffffff9g12/7f7bffbg16/eg",
  "11/eg18/bg10/eg12/bg16/eaffffeag17/efffffeg270/dg16/bffffffdg40/bffffffdg11/dg141/efff",
  "fff77fffeeg23/7g13/7ffffff6g11/6ff6g10/eeffffffff7ff777g14/eg125/dffdffffffeg17/effeg1",
  "2/ddg16/ddfffeg22/dfdfefffddfffeg24/dg41/ddfffff7ffffdg36/7g11/5ffffffffef3f7fff5fffff",
  "7f6fef6fffff3f6fef7fffff7f6fff4d7fffffbfff7fffff4dffffff6fef5f7fff1fffefdfffff6dffff7d",
  "afffef6fff6dffef7f"]

/-- Packed bitset 11 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask11 : Nat := sunMask% [
  "g15/efffffeg49/7fffbfffffeg23/bg11/ag137/7ffffffffbff3ffbffbg20/bff3g11/7g29/7ffbff7ff",
  "fffffdffffffff6fffffffdfff6fffff7g17/7fdfffefffff7fdg27/eeg35/effff6f9fffff9fff6eg11/b",
  "bfff6fffff7b9fffffffffdfffffffdg15/7fffff6g11/5fdfffffdfffffefffffbfff7fbfff7f7fffdfdf",
  "ffff5g21/77dfffffffff777g39/dffffff7g12/7fffff7fffdfddffffddg16/bg15/efeg23/efffdfddff",
  "ffffffcfefffcecdffffcdfffeeg267/eeg17/eg34/eg17/eg157/5fffffffffefdfef6f7g15/5fdfffff7",
  "g19/ef676fff57g24/cfefffeffff77fff6f7g15/77g11/7ffefffffff57g20/eg13/5g17/dfffffffffef",
  "fffffff7fffffff7g122/df9dffbfddg21/bbg22/bdg27/dg13/ddfffbg18/3fffff7fffffffef7f6fff7f",
  "3fff7f3fff7fdfffff7fffff7g11/7fff7b7fff7f7fff7e3fffffffff6f6fffff5feffa6fffffffffea3g1",
  "0/bdffff7g17/7dg34/3fffff3dg17/dfffffdffffbfffff7g19/7g21/effff5g35/7ff7g15/efdfffffff",
  "ffefffffffdff7fffffffffbg17/bfffbg17/7fffffdfffffffefffffefff7fbfffffffff7fffffdfffff5",
  "g17/3fffff7fff6g11/efffffffffbfb7ffffaa9g15/dfffbfffdfffffffff23ffff5757g21/ef7bffbg19",
  "/dg27/bg23/bg17/bfffffeg17/efdfffefffffffdg262/dg16/bg18/dffffbg30/dg11/dg141/effffff7",
  "7g27/77g13/7g20/7g24/777g14/6g11/bff7ffffffffcg17/5g11/5ff7g20/7ff7ff2g11/5ffffffff7g1",
  "4/2ff7ffdffffffffdefffdg13/effedg12/dg18/efffffffdffdg15/effffffddfffeg22/dfddff7g17/d",
  "fdg12/dg26/7g26/7g11/dffffffff6f3dffff5fffef7fef6f6fff7f3fef6f5fffffffefff7dfffffdg10/",
  "6fefff6fffffffff7f3fffefdfff7f6dffff7defff6fffff7dff6f7f"]

/-- Packed bitset 12 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask12 : Nat := sunMask% [
  "fffff5g13/6fefffffbfffffffff7g15/5fffff5f5fffdf3fff7fafafff4feg13/7fcfffffcfefff0fefff",
  "2fff7f35fffffffff7fff5fffdfdfffffff79b35ffb9b9d7fdf55fff77f7ff3357fff7ffbbfbffb9355fff",
  "ffffbdbdff7575ff5575575ffff7bfffdf77f77bbff7fffffff7ff75fffffdf3bf3ff39fbfffff35dfdff5",
  "f7fff5fbff3fdffffff3fb37f3fbfdff9bf7fb9f35fffff7d7df7ddbff3fffdff7dfffffffc6ff5fdffddf",
  "f6fdfff6e6fff7fffff6e5fffff5dffef47fd7f57fffffdff6f6ffffffffe6f4dfe7feffd7f5ffffffffd7",
  "f6ffcff7ffefffdfcfe57ff6f9fff5f9fff6fffff4ecfff7bbffd4a9ff77bbff55fdfff5fdfffff9fff4ff",
  "fff7fbfff6afff77efff5fffff75fdff5ffdffffeeffffeaff55bff777f7fffdfdf7ff75ff77f7g14/7575",
  "fffdfff77777ffff75g20/7ffdf7f7ffff7df7f77575fffffff77f77fff5f5faedfddbfffddg16/bfbf8f9",
  "g25/edcfffafbfbfaeafcdfc9f8fbecfeffedfcdecffcdefffefffffeffc8fdfee6f5fffffff7f677fffff",
  "ff7f77ff7c46ffff5fddffffff7df77f7fffffedcffdg18/7e667fff56fd6c5f5f7cf67f6cf77ffccefdg1",
  "2/7f7f7ff75fff3bb73f3b37bfff577dfffffff7f777fffff5ffffff3b3337fffffff11fff31575ff75755",
  "g12/71fffdfffffffbefbffbffbfffeffffefeeffbffbffafebffbffbfffeeg16/efffffeefffffeffffff",
  "fffaeffffefeeffefffffeg11/eg124/62ff1f3f3fbfef675f676e7g15/9f9ff75e4f77f77g13/27222f6e",
  "466df29a8ffffffff67fffeeffcdaffaefaff62df74e5d6e4ff7ffffff6f67ff66ffff7ff7ff6cfffffff7",
  "g20/6dffffeffeff6ef6fff45g10/edeff6456ff66ffff64f6fff44eg124/df9dffbfddffffffffdfdg10/",
  "bbfffdfddg15/b9dffdffdg15/b9g15/dffdfffbfffffffdffffff63ef373b7f37ffe75f6f7e4ffb733f39",
  "5f1ff7575df5fe55fff7773ff31d755f7dfb73372f4f67ff7e3f73737ff776677f575d35f37f2ff62ff1ca",
  "15g121/4ffffff3bf76f7fffeffeff7bfbfff9fafffbbffdfdffff77fffd7ffff5effffd33fff7fb3af7f8",
  "baff30faffff7ef5e47ffdfffefff2feffff7ffdefffff3bff957fff7f6ffe4f3fffbf7g12/7ff5577f755",
  "fffbbf6ffffda3f32f2bf3f5f7ff6f7ff6cffff645effefdf7f2ff2ff62ff3ff35f25ff7g12/765f5f3bb7",
  "7ffb321g15/dfff3fff1f7fff6f7b33277e5647ffffffbfdfffffffff7656f7bffbfffffffff65efff46f7",
  "ff93f1dffef7ff67g10/9bbfff3ff5df56f4dffff5ffffb3ff57f7dffffffff2a6fff3a8ff46ecffffffff",
  "77efdf5fb7ff0feadf0fa1df27f37ffffffff7ffff7g11/e3f3ffffffff77f77fffffffffbb7ffffeff3ba",
  "f7fe7ef7fafe2ff6fa6ff67f6ff67f67fefaeffffffffebag122/bdfffffffbbfffffdfffdg10/d9bffff9",
  "fdffddfdffdffdfffff9fffffffffbbbfbffbdffd9bbffddfdg11/dg139/244fffb9f355ffefdfeedfcg14",
  "/bbbbfffffff75ffd5bffb9d6fcffdffffff2bfac5fffffff8ceefffffff64df4527fafffffffff22fffff",
  "ffff3fbff7ffefdffecfdg15/5fdd774fcd7f5fd53ffffdfffffff32ff7fa2f55ff3f6f7cff4ff65f45fcd",
  "ffdbdfffff0fffff00f75efcffdffdffdefffdfffdfdfffffffedcedfffdfddedceddg13/ddffdefeeffef",
  "cffdfefeffffeefffededdecdeddfcfefffcfffdfffffff5ffdffdffddfffffff7g11/dffdg14/df7d5fff",
  "ff7f5fffffff7fffffffff5ffdg14/7fff7fffffffdfffdfdffddff6f35f97357ffe77ff66f6ffb733ffc6",
  "75ff7f77df56f45f5ff55fff337f56f6df7f327faef4ff17b1ff0675fff7765f4f745f6f36ff0ff6dff6f5",
  "5"]

/-- Packed bitset 13 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask13 : Nat := sunMask% [
  "fffff5g13/6fefffbfbfffffffff7g15/5fffff5f5fffdf3fff7fafafff4feg13/7f4fffffcfefff0fefff",
  "2fff7735fffffffff7f7f5fffdfdfffffff79b35ffb9b9d7f5f5577f7777ff3357fff7ffbbfbf7b1355fff",
  "ffffbdbdff7575ff5575575f7ff7bfffdf77f773bff7fffffff7ff75fffffdf3bf3ff39b3fffff35dfdff5",
  "f7fff5fbff3fdffffff3fb37f3bbfdff9bf7fb9f35fffff7d7df7ddbff3fffdf77dfffffffc6ff5fdffddf",
  "f6f5fff6e6fff7f7fff6e5fffff5dffef47fd7f57fffffdff6f6ffffffffe6f45fe7f6ffd7f5ffffffffd7",
  "f6ffcff7ffefffdfcfe57ff6f9fff5f9fff6fffff4ecfff7bbffd4a9ff77bbff55fdfff5fdfffff9fff4ff",
  "fff7fbfff6afff77efff5fffff75fdff5ffdffffeeffffeaff55bff777f7fffdfdf7ff75ff77f7g14/7575",
  "fffdfff77777ffff75g20/7ff5f7f7ffff75f7f77575fffffff77f77ff75f5faedfddbfffddg16/bfbf8f9",
  "g25/edcfffafbfbfaeafcdfc9f8fbecfeffedfcdecffcdefffefffffeffc8fdfee6f5fffffff7f677fffff",
  "ff7f77ff7c467fff575dffffff7df77f7fffffedcffdg18/7e667fff56fd6c5f5f7cf67f6cf77ffccefdg1",
  "2/7f7f7f775fff3bb73f3b37bff7577dfffffff7f777fff7f5ffffff333337fffffff11fff31575ff75755",
  "g12/71fffdfffffffbefbffbffbfffeffffefeeffbffbffafebffbffbfffeeg16/efffffeefffffeffffff",
  "fffaeffffefeeffefffffeg11/eg124/62ff1f3f3f3f6f675f676e7g14/b9f9ff75e4f77f77g13/23222f6",
  "e466df29a0ffffffff67fffeeffcdaffaef2ff62df74e5d664ff7ffffff6f67ff66ffff7ff7ff6cfffff7f",
  "7g20/6dffffeffeff6ef6fff45g10/edeff6456ff66ffff64f6fff44ef7g122/df9dffbfddffffffffdfdg",
  "10/bbfffdfddg15/b9dffdffdg15/b9g15/dffdfffbfffffffdffffff23ef373b7f37ff675f677e4ffb733",
  "f395f1ff7575df5fe55fff7773ff315755f7dfb73372b4f67ff7e3f33737ff776677f575d35f37f2ff62ff",
  "1ca15g121/4ffffff3bf76f7fffeffeff3bfbfff9fafffbbffdfdffff77fffd7ffff5effffd33fff7fb3af",
  "7f8baff30faffff7ef5647ff5fffefff2feffff7ffdefffff3bff957fff7f6ffe4f3fff3f7g12/7ff5577f",
  "755fffbbf6ffffda3f32f2bf3f5f7ff6f7ff64ffff645effefdf7f2ff2ff62ff3ff35b25ff7g12/765f5f3",
  "b377ffb321g15/dfff3fff1f7fff6f3333277e5647ffffffbfdfffffffff7656f7bffbfffffffff65efff4",
  "6f7ff93f1dffef7ff67g10/93bfff3ff5df56f4dffff5ffffb3ff57f7dffffffff2a6fff3a8ff46ecfffff",
  "fff77efdf5fb7ff0feadf0fa1df27f37ffffffff7ffff7g11/e3f3ffffffff77f77fffffffffb37ffffeff",
  "3baf7fe7ef7f27e2ff67a6ff67f6ff67f67fefaeffffffffebag122/bdfffffffbbfffffdfffdg10/d9bff",
  "ff9fdffddfdffdffdfffff9fffffffffbbbfbffbdffd9bbffddfdg11/dg139/244fffb9f355ffefdfeedfc",
  "g14/bbbbfffffff75ff55bffb9d6f4ffdffffff2bf2c5ffffffb8ceefffffff645f4527f2fffffffff22ff",
  "fffffff3fbff7ffefdffecfdg15/5fdd774f4d7f5fd53ffffdfffffff32ff7fa2f55ff3f6f74ff4ff65f45",
  "fcdffdbdfffff0fffff00f75efcffdffdffdefffdfffdfdfffffffedcedfffdfddedceddg13/ddffdefeef",
  "fefcffdfefeffffeefffededdecdeddfcfefffcfffdfffffff5ffdffdffddfffffff7g11/df7dg14/df7d5",
  "fffff7f5fffffff7fffffffff5ffdg14/7fff7fffffffdfffdfdffddff6f35f97357ffe77ff66f6ffb733f",
  "fc675ff7f77df56f45f5f755fff337f56f6df7f327faef4ff17b1ff0675fff7765f4f745f6f36ff0f76dff",
  "6f55"]

/-- Packed bitset 14 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask14 : Nat := sunMask% [
  "fffffdg65/7g23/7g148/7g11/5fffffdfbfffffbfffffffff7fffff7fffff5fbffffdg10/7fffffffffbf",
  "ffffff5fffff7fffffffbg10/dffffffff6fffffffdfff6fffff7fffff7g13/dfffefffff7fdg23/dfffff",
  "ffff7fdg33/6f9fffff9fff6g11/7fbfff6fffff7fbfffffffffdfffffff9g15/7fffff7g11/7fdfffffdf",
  "ffffefffffffff7fffff7f7fffffdfffff5g21/7f5fffdfffff7f7g33/7fffffff7fffff5g17/5fffffffb",
  "g21/bfffbg27/efffffefffbg15/efefffffefffffefefffefffffffffeg257/eg53/eg17/eg157/1fffff",
  "ffefefdfef6f7g15/9f9fff5f6g19/ef2f2fff5f7dg22/cdafffefbfff3fff6f5g13/ef7fffeg11/eg29/e",
  "g41/eg141/bfffbfddg10/dg11/bg47/bg18/dg22/37ffff77ffff7fefff4fffffbfffff1fffff5fffff77",
  "ffff77ffff5fffff7fffff37ffff77ffff3fffff7fffff67ffff5fffff7g11/17g131/7g62/7ff7g48/bff",
  "f9g11/5fbfffbg17/7fffff5fffffbg11/3fbfffffffff7fffffdfffff5g13/bfff3fffff7fff7g21/bfbf",
  "ffffbfdg15/dfffbfffdfffffffff3ff7ff5f57g23/7bg13/7g14/dg29/dg59/dg11/dg88/bg173/dg35/d",
  "fffffbg11/bg17/dg153/4fffffff7dffffffffdg32/5g23/5g22/75g26/bfffffefffffcg17/5fffff4ff",
  "fff5g23/7fffff3g11/7g23/2g14/defffdg13/efffdg12/dg26/dffdg16/dfffffddg22/dg29/dg24/7g4",
  "1/7g11/dffffdfff6f35ffff5fffef7fff6f6fff7fbfff6f5fffff7dff6f75ffff55ffffb7ffff6fffff37",
  "ffff5fff7f3fffef7fff7f65ffff65ffff6fffff7dff6f57"]

/-- Packed bitset 15 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask15 : Nat := sunMask% [
  "fffff5g47/dg11/dfffff7fffafffffeg13/7g23/7g124/7g11/7g29/5fffff5g15/bg11/bfffffff5ffff",
  "f7fffffdg24/5g10/dg15/eeffffffdfffeff7ffffd7fffffdg14/efcdg22/eg12/dfffed7ffffbfffffbf",
  "ffeg12/bbfffefffffffbfffffffffdg19/bfffeag16/dg13/efffffeg11/7fffffff7fff5g22/75ffffff",
  "f7ff77g39/df7f7ff7ffffffff7fff7fffff5fffdfddbfffddg16/bg31/efffffbfffbfafafcdffdfdffff",
  "fefffdfcdefffcdefffefffffefffag15/7fe7g11/7ff7fefffffdfffffffff7g11/effffdg20/efffffd7",
  "ff6fffff7ff7ff6ff7ffffeg137/eg13/bg11/bg27/effffffeg10/eg157/1fffffffefe75f7fff7g15/df",
  "9fffff7g19/2fe22f6fc6edfffedg13/efffcdaffbefaff72ffffe5g13/6ff7ff7ffffffff7ffeg29/6g11",
  "/6ff6g16/deff6ff6ffefffff6ffffffffeg124/dffdffbffdg53/dg35/dg22/3f7fff3fffef5f7fff5fff",
  "ff3f7fff3fffdf5fffff5fffff7f7ffb5f7fff7ffffb3f6fcf6ffffe7fffff7ffffe6fffff5f7ffb7f6fff",
  "2fffee1g132/7g21/eg19/dg11/dfffff7fffef7g15/efdfffffffffeg20/3fff9g13/bfffbf7g15/5f7ff",
  "fdfffffff6fffffafff2f3fffffffff7fffffcfffff4feg11/2fff2fffff3fffdg21/bfb7ffffbbbg19/3f",
  "ff5fffffffffbff7ffd757ffffffffdg12/7ffbffbg28/eg18/bg10/eg12/bg16/eafffffaffffeg12/eff",
  "fffbg263/bbfffffdg16/bg12/dfffffdfffffdg22/bffffffdg11/dg145/bff377ffeg23/bbbfffffff7f",
  "fff7bffbff6g11/2ffaf7ffffffffefffffffff7fff77g14/ag125/dffdfffffdeg20/effffffffefffddg",
  "17/deffeg11/eg10/dfdfeffffdfffeg18/dg46/7d5fffff7g41/7g16/dfffff3dfff35ffff77fffff7fff",
  "f37fffe77ffff77fffef4dffff5dfff37fffff6dfffb2fffef5ffffb5fffef5fffff6dfff77dfff36fffff",
  "6dffef5f"]

/-- Packed bitset 16 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask16 : Nat := sunMask% [
  "fffffdg13/7g17/7g15/dfffffdfdfffdf3g29/dg11/3fffff7fffffbg10/7fff5g14/bffffffff9f7fff5",
  "fffff7fffff3ffffffffbffffffff7g11/dff7ff7ff5ff5ffdfffffbg14/7g11/7g26/dff5fffff7g32/df",
  "f5fffff7g26/dfff5g10/dg24/dffffcfffffd7g19/effcdfffffffdffdffffffffdffeffffffffefffdfc",
  "ffdg11/9g26/7ffbff5ffdg11/9g11/bg14/5g11/5ffdfffffefffffeff5ffff77ff7fffffdf7fff7ff7g1",
  "7/7ff5fffffff77ff7g41/7f77ff5g17/5fffffffbg21/bfbfffbg31/bfffbfaeffeffffffffeffeffffff",
  "fefffefefffffffffeffeffffffff5g11/7g23/ddffffff7dff7fffffffedfffdg22/7ffffffd6cffff7df",
  "f7f6cfffffcg16/7fff7ff7g10/7fffffffff7dfffffff7ff77fffff5ffffff7fff77g19/7ff55g12/77ff",
  "fdg16/bg17/bg11/bg199/73ff1fffffffefff5f77g20/9fffffff7fff7g13/27ff2f6effeg19/eeffcdaf",
  "ffefafff2df7ff5f7ffff7ffffff6fffff77g40/6dg34/e4ffff6fffff64fffffcg135/dg29/dg17/dffff",
  "fdg35/dg11/dfffffffbff7g11/5ffffffffbff3ffbff3fffff5fffff5fffff77ffff1fffff7ffbffb7eff",
  "f67g10/7fffff67ffffdfffff7fefff2ffbff1g122/5g23/bfffffbfffffbfffdg23/dfffffffbfff7g19/",
  "4fffdfffffff6g16/3bff9dg18/7g15/df7fffd7ffffbf6ffffdafffaf6g15/cfffffc5effffdffffff2ff",
  "faffbfffff7fff7g12/77ffffbfffffffff7g19/3fff5fffff7f7fff77g24/77ffffbg18/5ff7ff9ff5fff",
  "ff7ff7g17/3ffdff5ffffffff5fffff7ffdff7g11/6ffffffff4ffcffffffff7fffff5fffff7fffff0ff5f",
  "f3fff7g13/7g23/7g15/7fffffff3fff7fefff7fffffff6ffeffffffff6ffe7feffeg133/bdffffffffbff",
  "fffdg23/dffdffdfffffdfffff9g13/bfffdffffffffdffdg152/dffffb9fffdg25/bffbg13/bfff9d6fff",
  "fdfffffffbffc5fffffffcffeg26/3g10/bfffffffffdg29/cfffffdg14/bfffffbffdffffffffcffcg13/",
  "bdfffff8fffff8g15/defffdg25/edffdg14/dfffdg25/effdfecfffdfcg17/5ffdg14/7g33/7fffff7g37",
  "/7fff7g13/dffdfffff3df9ffdfffff7ff7fffffbff7fffff7ff7ff7df5ff4ff5ff5dffff3ff5ff6ff7ff2",
  "ffbff4ffffffff5ff5fffff7df5ff7df7ff6ff9ffedffff5f"]

/-- Packed bitset 17 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask17 : Nat := sunMask% [
  "g19/7g17/7g23/7fffff3g29/dfffffdfffff5fffff7g125/bff7g26/bffffffff7ffdff7fffff7g17/7ff",
  "fffdff9fffffdffdfffff7g17/7ffffffffceffffdffffffeg29/ef6fffff7g23/5ffeffeffdff5fffffff",
  "fdff6ffeff7ffeg12/ef9fffff9fffeg17/efbfffffbffddfffffdfdfffffbg26/dffffffffdffdffdffff",
  "fefffffeffddffff7ff7fffffdfffff5g20/7ff5fffdffff7ff7g41/7ff7df5g15/df5g33/ag33/afffbff",
  "fbg11/efefffffefffffefefffefffffefffaffffeeg11/eg16/eefffffdfdffffffffdg36/eg13/dffcff",
  "ffecfffffccg125/eg11/eg29/eg23/eg17/eg154/2ff1fbfbfbfffff5ff7g18/9f9fffdf6g19/a7af2fff",
  "ff7ffb9g10/6ffffffffcfafffefafff2ff7ff5g20/7g77/ddffff7fffff5fffffddg131/bg29/dg59/dg2",
  "5/7g11/7g17/3fffff5fffff7fffff7fffff5g11/3fffff7g11/7fffff6fffffdfffff7fefff2fffff1g25",
  "1/dg41/dfffffbfefffffafffaffbg14/cfffffcg13/afffaffffffffeg17/7ffffbfbfffffbf7g15/dfff",
  "ffff5fffffffffbf6g26/6ffffbg12/6dffff6fffffbg11/7g17/bfffff7g17/7g23/6g11/7fffff7fffff",
  "3fffff2fffff2ffbg26/effbffffffff7g14/bffffffff3g11/affeff6ffeffffffff6ffeffeffeg134/df",
  "fffffffbfffffdg15/bg10/ddffffdffdfffff9fffffffffbfbfbfffdffffffffddg154/4dffffdg41/5g3",
  "5/edfeffffffff4ff6fe7g11/7g10/bfbfffffefdg27/cfefffffdfbg12/bbffffbff5fffbfeffdff4g13/",
  "bdfffffafffff88g19/dg21/dfdfedcg29/dffffeg14/dffddfdffcfffffcg14/dg14/7g41/7g17/dffdg1",
  "4/7g11/dfffffdffdfffef3ff9ff5g20/eef7fffff7ffdef7ffdff5fffff3g11/3ffbff5ffdffdffeef7ff",
  "fff7ffcff4ffeff6fffffefffef5f"]

/-- Packed bitset 18 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask18 : Nat := sunMask% [
  "ffffff99fff9ffffdfffffffbfffbf9fff5ff7ff5g20/7ffffbbff3f97ff5ff3ff7bg10/5dfdff5f9dffdb",
  "f7fffbf5ff39g121/3ff7g13/ddffdfbfffff9bffdfffff7bf5fffdffff7f9ffff9f7ffffffff7fb3ffdff",
  "3fffbf7fffff7ff5df7ffff95fffbd5ff7df3fffffc6f5ffdffffff6fffff7f7fff7g11/7fdfffef6ffd7f",
  "5g23/5ffeffeffd7f5g11/4ffcff5g15/6f9fffff9fff6ffffcffdfff7fbfff6fafff7f9ffddffff75fdff",
  "fffbfffffffffeffff7fffff77ffff5fffff77fdff5ffdff4ffcffffffff57f9ffeffffffffdfffffdg23/",
  "dg35/dg14/effeffeffcffeffcg17/bbfffffbg20/afffffffffefefefffffffbfffbfefffffafffbfffff",
  "ffffbfbbffefefffefefffffffefffefffbffbffaffffeefffdffffdffefdg14/ecfffffdfddg12/dffffd",
  "g26/efffffefffffffdfdcffdfddg132/eg11/eg29/eg23/eg17/eg29/eg124/2ffbfbfbfbbfffffff77f7",
  "g15/bfbbff7f6g19/a72f2ffffffff3bffbfffffff6fffff7ff6fafffabbfbf3bf66f7ff6g12/7g15/ce5g",
  "21/dfffffefffffeg12/eg17/cffffe4g12/7g124/aefbbffbfd9ffffffdecfcffffffffaff8fffdfddffc",
  "fedffffdddffffbg19/effabffdg13/ddcffffbg16/1bffff7bffffffcfff4fffffbfdfff1fffff5defff7",
  "dffff7fdfff5dg10/3fdfff5bffff3fffff7fffff6ffffffddfff3fffff3fffff19g142/efff7fffffffef",
  "ff7f7g11/7g35/6fff7feg11/eg11/7fff6fffdfffffff7f7fdfff4fbf3fbfdf6g13/7fffff5fffffbg11/",
  "3fbfffffff3fffff7fcfff6f4g13/9fbfffffff7ffc7fdfffff7g13/bf3fff9f3f4g15/dfffffff5ffffff",
  "fb73f6fffff5g20/4ffff9dffdbfffffff47ffff6fffffbfffdfffffff6g21/9f7g17/7fffff7fffff7fff",
  "ffffffbf7g11/7fffdf6fffbf3fffdf6fff9f2ffbff9ffbffffffffdg11/eff2ffffffff5fffff5fffffff",
  "f3ffffffff3g11/aff2ff4ff6ffffffffcff7ffcffeg134/ddf9fbfffbfffffdfdfdg11/9g11/dffffdffd",
  "fbfffbfffffffffbfbf9fffdfffbffffddg15/dfffffdg132/c5fffddff7dg26/5f7dfffffffd7f7ddfff7",
  "dg12/dffffdg19/cff6dcfff7g23/7ffffffffccfdg17/dbffcfedff5ffddffffdg16/5bfe3f6bfdff4ffe",
  "6ffdfdffdf9dff5ff9fffdf82f59feefffddfffdffffdg13/cfffdfffdfddfdcffdffffffdg11/efefffdf",
  "fffdfeg14/ddfdffdddcg18/df5ffdffddfffffff5df5fffffffffdf5ffffffff7dffdg13/7ffffffff7g1",
  "1/7g14/7g11/dfffdfdffddffef3df9ff5fffef7fefef6fbfbfbg11/7dfdef7dfdff5dbfff3bffffffbfff",
  "3fbbffffffbf3bfeef6fffef6dfcff4daeff2bffffffffef5d"]

/-- Packed bitset 19 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask19 : Nat := sunMask% [
  "g16/dg13/dfff5fffff5g26/bffff9fffffffff7g11/5fffffffbfffdg11/7g122/bg16/ddg10/dg23/dg5",
  "3/ddg11/c6f7fffffffff7fffff7f7fff7g11/7fffffeffffdff7g23/5ffeffeg23/5g15/6f9fffff9fff7",
  "ffffcffffff7fffff6fafff7fbfffdfffff5fdfffffbg47/dfffffffff7fbffeffffffffdg29/dg50/effe",
  "g11/dg17/bg27/bfffffffffefeg25/bg21/efeg279/eg29/eg23/eg323/5g83/7g125/efbfffbfdffffff",
  "fdfdfdg15/dfdfffefffffffdfdg47/cg21/3fffff7fffffffcfff4fffffffdfff1fffff5g11/7fdfff5g1",
  "1/bfdfff7fffff3g11/efffffffdg15/1g147/7g11/7g83/6g13/7fffffffff7fffff6g13/7fffff7fffff",
  "bg11/bfffffffff3g11/6f7g23/7fffffdg25/dg45/5g25/9fffdffffffffefffffefffffbg107/efffffb",
  "fffffbffbg23/3g23/7ffffffffbg14/3g158/ddg13/dfdg13/9g11/dfffffffdg15/bfbg31/dfffffdg13",
  "2/cdffffdff7g27/7f7ffffffffd7f7g19/dg29/cfff7g23/7ffffffffcefdg17/dfffffffff7g25/5fff7",
  "f6ffffffffe6g13/5ff9fffffe2ffffeefffdfffffffffdg13/cfffffffdfffffcg21/efeg33/dg19/dfdg",
  "27/dfdfffffffffdg64/dg12/ef3ff9ff5fffef7fefef6g17/7fffef7ffdff5g17/bg11/bfffffffffef6f",
  "ffffffafff6fffffffffef5f"]

/-- Packed bitset 20 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask20 : Nat := sunMask% [
  "g16/dg17/5ff7ff5g20/7g17/7ff7g11/5dg10/dff7fffff5fff9g144/bfffffbg10/bg17/9g49/dfffdff",
  "fffffc6f7ffdffffff6fffff7f7fff7g13/dfffeffffd7f5g23/5ffeffeg23/5g15/6f9fffff9fff6g11/7",
  "fbfff6fbfff7f9fffdfffff5fdfffffbfffffffffeg11/7g11/7fdg11/cffffffffd7fbffeffffffffdfff",
  "ffdg23/dg50/effeg11/cg17/bbfffffbg20/bfffffffffefefeg13/efffffefffbg21/efeg18/bffeg257",
  "/eg29/eg23/eg172/effbfbfbfbbffffffff7f7g15/bfbbffff6g19/ef2fag31/afffefbfbf3fff6f7ff6g",
  "12/7g15/ef5g27/efffffeg12/eg22/eg139/efbbffbfd9g10/cg11/bfffffffffefeg12/bg42/eg21/3bf",
  "fff7bffffffefff4fffffbfffff1fffff5dffff7dffff7fffff5dg10/bfffff7bffff3g11/6g23/19g146/",
  "7g11/7g97/7fffff5fbfffbg17/7fffff5fffffbg11/bfbg21/5g13/bfffffffff7fff7g21/bfbfffff3fd",
  "g15/dfffffffdfffffffff3fffffff5g25/bfffdffffffff47ffff6fffffffffdfffffff7g21/9g19/7fff",
  "ff7g41/7fffdf6fff9f7fffffdg26/3g14/dffffffff7g23/3g158/ddg13/dg15/9g11/dffffdffdg15/bf",
  "bfffffffffbg160/c5ffffdff7dg37/dff7dg48/efff7g23/7ffffffffecfdg17/dbffffffff5ffdfffffd",
  "g16/5bff3f6ffffffffe6ffdg10/5ffdfffdfc2f79ffeg13/dg13/efffdfffdfffffcg21/efeg53/dfdg27",
  "/dfdfffffffffdffdg13/7g47/dfffdfdffdfffef3dfdff5fffefffffef6fffbfbg11/7dffef7dfdff5dff",
  "ffbbg10/bg11/bfffffffffef6dg10/6fffffffffef5d"]

/-- Packed bitset 21 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask21 : Nat := sunMask% [
  "g16/dfffffffbfffffbfff5ff7ff5g20/7ffffbbff3g23/7ffdff5fbdfffff7fffff7ff3g122/bg17/dfff",
  "fbfffffbbg11/5g10/bffffff7g10/bbg11/7g29/3fffffc6f5fffffffff6fffff7f7fff7g17/ef6ffdg26",
  "/dffeffeffd7g13/cffeff7g15/6f9fffff9fff7fffffffdfff7fffffefbfff7fbffddfffff5fffffffbg2",
  "6/dg11/dffdg15/7f9ffeffffffffdfffffdg23/dg53/effeffcffeffeg17/bg27/afffffffffefeg21/af",
  "ffbfffffffffbfffffefffffffeg21/affffeeg11/efdg14/eefffffdfdg45/eg13/dffcfffffdg132/eg1",
  "1/eg29/eg23/eg47/eg244/7g95/dfffff7g12/7g125/efbfffbfdg11/dg15/dfdfffefeg55/eg21/7g13/",
  "efff4g11/1fffff5feg15/5g11/3g23/6g23/1g147/7g65/7g49/cg35/bg11/bg23/cg49/bfffffbfff5g2",
  "3/5ffffffff7ff6fffffdg20/cffffbdg11/6fffff7fffffbg11/7g41/7fffff7g17/7g17/7fffff3fffff",
  "7fffff2ffbffdg11/dg11/eff3ffffffff5g14/3ffffffff3g11/bffeff4g11/cff7ffeffeg134/dffffff",
  "ffbfffffdg15/bg11/dg13/bfffffffffbfbfbfffdffffffffddg154/c5ffffdg30/dg10/dg47/cff6feg2",
  "7/7ffffffffcefdg17/dfffefefff7g25/dfffbfeffdffffff7ffffdffdfbdff7ff9fffffa2g10/dffffff",
  "ffdg13/efffffffdfdffdcg34/eg14/dffdffdffcg18/dfdg56/7g47/dg12/ef3ff9ff5fffefffffef6g17",
  "/7ffdef7ffdffffffff7g11/3ffbg11/eeg10/cff4ffeff6fffffffffef5f"]

/-- Packed bitset 22 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask22 : Nat := sunMask% [
  "ffffffbbffffffffdg17/5ff7ff7g20/7ffffbbffbffffffffbg14/5fffffffbfffdffffffff7ff3g122/b",
  "g17/dg11/bg11/5g17/7g10/bbg35/5fffff3fffffc6f7fffffffff7fffff7f7fff7g17/ef6ffdg26/dffe",
  "g26/5g15/ef9fffff9ffffffffcffdfffffffffefefffffbffddfffffdfffffffbg47/dg11/9g11/dg80/e",
  "ffeg11/dg45/afffffffffefeg21/bfffbfffffffffbfbfffffffffefeg26/eeg11/efdg14/eeg59/eg13/",
  "dg135/eg11/eg29/eg23/eg292/7g114/7g125/efbfffbfdg11/dg21/cfeg55/eg21/1fffff7fffffffeff",
  "f4g11/1fffff7feg15/5g11/bfffffdfffffbg11/6g11/bg11/1g143/efff7g67/eg11/eg11/7fff6g23/7",
  "fffffeg25/bg11/bfffffffffbg11/6g37/7g23/dg23/7fffffffb7ffffffffdg25/bfffdg134/3ffbg29/",
  "3ffffffff7g14/3ffffffffbg14/bg158/dff9fffffbfffffdg27/dg13/bg11/bfbfffdg164/cdffffdff7",
  "g38/d7fffffff7g43/efff7g23/7ffffffffdefdg21/efefff7g25/dfffbfefffffffff6fffffffffbfff5",
  "ff9fffffa3g10/dffffffffdg13/eg12/dcg34/eg44/7g38/7g17/7g60/ef3ff9ff5fffefffffef6g17/7f",
  "fdef7ffdffffffff7g11/bffbffffffbfbfffffffffeg13/2g11/5f"]

/-- Packed bitset 23 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask23 : Nat := sunMask% [
  "319ff5ffffff2a885420a84ca2aa6f319f55f08854f0a84435d95539db5d34af64208844208844208c5f60",
  "a84462aee764dc5f20886422fa6fa2aae6339f1ff1bf1f288f1fac8f8fa08f0f31bf5ff08f1f74ef4f31ff",
  "1ff9df1fffffffa08f0fa48f4f3aaf3f288f0f62af3fe4df4feccfff30ff3fa48f1fbfbf37b1b915f8803f",
  "a0800ca0808g13/b0f006b1d115b1d315acaf14af8014a6a266a0803fa08f04e08424e4d44fa2a2f6a0f0a",
  "4ffffff319fb5ffffff38989d20888dff898f7199d5f0c8952fa89531db9731db95ffffff2488852288c52",
  "0889f65ccc5f88f8f64dcef319fb520faa5b0f887b19fbd79b3bd2980fd6988aca1f1af75f5fdf3afbe21b",
  "2ac31d1fdb9dfbd25afac3991bd2180fc2180ff3195bd65c4ec75d5fd3f80ac65f4ecb191bf319f5f31b15",
  "f39917f31935fffffff31935ff1915fb1b15f31d15fbfdbdff5bf5f73915fb1915f7f915ff9915f739d5f7",
  "5d5ffb1d97f31f97fb1915fb99fddb9b99dac889cffffffe8988fb9999dfaaabfa8b88dffffffb9dfbfafa",
  "f8db9999fa88fcca8889fbaf88cecccccecdcccecccecffffffa888df339f55bfb9fd2aa276b888cce4c44",
  "f3591d5f08154ffffff35d955ffffffacafec28ff446faf66ffffff2f844464d4f4ffffff60806424f064e",
  "888cefffffff5f5556cd55565df5ce4dd5f77f555f4d754fffffff5f55575d75564ff556cd554ffffff6fd",
  "5fffddddd74d55566f77664d57464f5f5e4f7f6bfdf5531f315ffccdd32d00fb0f0af31d5f5f0c81530f08",
  "531d11531d315fcef0530c90530c04572e27f30c1f574c4257cf45d72e2f7b8f8adb0c807g120/399f15ff",
  "ffffa8841422a22eg13/88c9e62a22e39d115fffffff4bf042080046080e520881g13/64d45420812420f0",
  "24f08047399f1739bf9f28801620ef0ea0948fb1ff17f0f8f6ffffff31d317b9dbbf24ffff339f1720f466",
  "20811f208f0668848664d6462fcf2620f066e4cf46319f1531f515a9911c39900ca7900f319515f1911c21",
  "b004f1f19531d31527bf2465d44423b26621d41fa9f88cffffff6fd464219024ffffffaf988eb19ff531bb",
  "f53993f73193fdbf9g10/1d3f533b3f533fff739f3f535bff5f1d3f575d7f53193ff3f93f77f97fd75d7f5",
  "f5d7f531f3f5ffffff31ff1f31ff1f2f801f20bf4fa08f0f3f911ff0c01ff2a00f39d11f3fd31f24bf0f30",
  "800f2f806f20803f33b33f60a40f75d55f20822f20f06ff4c44fffffffbfb195a8f094f0c08cefc4cfb1f7",
  "95f0829fa0a086ffffffb1d397a4af84f191b5b191d5bf809fa8888ce086a4f5ddd5a080f4e0f0b4a48086",
  "31bf15f3b377288014a0808da0f00f319115f08f153fb40431f115ffffffacaf8c258004f0904424801ff2",
  "80956fa40564df446080f426f024a1880675df5f31ff1538811fa8898dafc30f3591f5f889ff38a11c31d3",
  "1531d33524aff520b1042f81457fd57f3f8184688504ecffccffffff20f92fa0830f339f9533f1153bb33f",
  "33931dbf919ff3b115ffdf5533b915b3f1953fd315f7bf153bb11533915533991f3391f5fbfd9d77d5553f",
  "913533f33ffffffff5df5ff1b11ff8801ff0800ff9999ff1911ff0801ff0a0fff1d11ff1f33ffdbf1fffff",
  "ffff804fff801ff0800ff0cf0ff4d6fff080fff4f22ff0810fb3bfb7ffffff2aa2b626b2eeg14/a2f633b3",
  "b7ffffff33f3f7aebfaef2a2f722aaf622a3bf22a2a662a6a766f6f632a2a622f2a6e6e6e6ff9f55ffb955",
  "ffa276ff915dff80cffff555ff90f4ffa044ffd9ddffd357ffbf55ff88ccff8054fffffffff254ff8e44ff",
  "ffffffa06cfff664ff9557319f1f31b1153b911731911dffd55f31f115f19f1531b115bff99df1d71535bf",
  "15ffffff3ff37735911fb9999ff1b71fffffff39913533f1f5f19117399f1f31b11f28801464e6ecb1911f",
  "75f5d5f8801422f00effffffb9df9fa6af85208004ffffffa98c9f60800461c414fddcccf0802f20f024g1",
  "2/31f3152f8414ad98fce5c44f31bf15f3a2b66ff44431fff539d3152fef0ce5c4f421f04421929f21800f",
  "61840475d555g12/a38f06ffffff33b3f728801420880cf0a0ffb9999df4811420a20431f19531d31525af",
  "f4a0880fa0f044f3b37fa48004719f15ffd4fc20f02430f026a08027bf9ffd35b1152c903426940cefd4ff",
  "359315f6bff624b08435df1537f3f724bf04269004ffffff24901f2f90046e9f0f6cd4442cb0f724f024a5",
  "900ff5ff1ffff99d6cf114e4f50cffffff75fb15fcf99efffffffdf99d75ff156cff0f64f10464ff4464ff",
  "5f64f1146cf52464fd4466f12464f124e4f10633ff3f31f11df9f03e23e22ea3e32f75d55ff5c47c65e44d",
  "31d11d39f31d25ef4c21c02c61cf4d21c01f21c01f69d40c65d44c21c02c21f06ca5c40e"]

/-- Packed bitset 24 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask24 : Nat := sunMask% [
  "319ff5ffffff28885420884ca2aa6f319f55f08854f0a84431d95531db5524af4420884420884420885f20",
  "884462ae6664dc4f20886422fa6fa2aa66319f1f31bf1f288f1fa88f8fa08f0f319f1ff08f1f64ef4f31df",
  "1f31df1fffffff208f0f208f4f22af3f208f0f62af2f64df4feccfef20ff2fa08f0fbfbf37b1b115a8801f",
  "a0800ca0800g13/a0f004b1d115b1d315a4af04af8004a2a266a0801fa08f04e08404e4d44fa2a2f6a0f02",
  "4ffffff319f95ffffff28889520888daf888f319995f088952fa88531d99531db95ffffff2088852088c52",
  "0889f64ccc5e88f8d64dccf319fb520f8a5a0f887319fbd31b1bd2980bc2180aca1f0af75d5fdf3afbe21a",
  "0ac31d1bdb9dbbd25afac3191bd2180ec2180bf3191bd65c4ec75d5fd2f80ac65f4ecb191bf319f5f31b15",
  "f39915f31915fffffff31915ff1915f31b15f31d15fbfdbdf35bf5f31915f31915f3f915ff1915f71955f7",
  "5d5ff31917f31f17fb1915fb99f9db9b99da8889cffffffa8888fb9999dfaaabea8a88cffffffb9db9dafa",
  "f8cb9999da88fcca8889fa8f88cecccccecdcccecccecffffffa8888e319f55bfb9dd2aa276a888cce4c44",
  "f319155f08054ffffff31d155ffffffacafcc20ff442faf66ffffff2f804464c4f4ffffff20806420f064a",
  "888ceffffff75f5556cd55464df5ce4d55f75d555f4d554ffffff75d55575d75564ff5464d554ffffff6fd",
  "5fffddddd64d55466f77664d57464f574e4d5f63fdf1531f115ffccdd30c00db0f00f31d1f5f0c01530e00",
  "531d11531d31534ef0530c00530c04532e23f30c0f570c40574d44532e2f7b8f8adb0c007g120/319f15ff",
  "ffff28801422a22eg13/8889c22a22631d115fffffff4af0420800420804420801g13/64d44420802420f0",
  "24f08006319f1731bf17288016208f0ea0800f31ff17f0f0f6ffffff31d117b9db9f24ffff319f1720f046",
  "20801f208f0660840664d4462f8f2620f026e4cf46319f1531b11529901421900ca1900f319115f1901421",
  "b00431d11531d31525bf0465d44423b26621901fa9f88cffffff6fd444219024ffffffaf988e319ff531b3",
  "f53993f53193fdbf9g10/193f531b3f533fff731d3f535bff53193f575d7f53193ff3f93f57f97f575d7f5",
  "75d7f531f3f5ffffff31ff1f31bf1f2f801f208f0fa08f0f3f911ff0801ff0a00f31d11f3fd31f24af0f20",
  "800f2f804f20801f33b33f60840f75d55f20802f20f02fe4c44fffffffbfb195a8f094a0808cefc4cfb1f1",
  "95f0809fa0a084ffffffb1d395a4af84b19195b191d5af809fa8888ce08484f5d5d5a080f4a0f0a4a08086",
  "319f1533b33728801420800ca0f00f319115f08f142fa00431d115ffffffacaf8c208004f0804420801ff0",
  "80046f840464df442080f420f024a0800675df5f31bf1528811fa8898caf810f3191f5f889ff20a10431d1",
  "1531d31524aff42081042f81446fc55f2f8104608504ecddccffffff20f12fa0810f339f1533b1153bb337",
  "33911dbf911f339115f7df5533b11533d1153fd31537bf1533911533915533911f3391f5fbfd9d77d5553f",
  "913533f337fffffff5df5ff1b11ff8801ff0800ff9999ff1911ff0801ff0a0fff1d11ff1d31ff5bf1fffff",
  "ffff804fff801ff0800ff08f0ff4d4fff080fff0f02ff0800f33bfb7ffffff2aa2b622a2aeg14/a2b633b3",
  "b7ffffff33f3b7aeafaef2a2f622a2e622a2bf22a2a662a6a666f6e622a2a622f2a6e6e6e6ff9f55ffb155",
  "ffa276ff915dff804fffd555ff80f4ffa044ffd9ddffd355ffbf55ff88ccff8044fffffffff044ff8444ff",
  "ffffff8064fff064ff9157319f1f31b11539911531911dffd55f31f115f19f1531b115bfd99d31d31535bf",
  "15ffffff3fb37731911fb9999d71951fffffff31913531f1f5b19117319f1f31b11f28801464c44cb1911f",
  "75d555f0801420f004ffffffb9db9d24af04208004ffffffa8889f208004608404ecdcccf0802f20f024g1",
  "2/31b115298014a988fce5c44f319f15f3a2366fe44431dff531d3152faf0465c4f421f04421801f21800f",
  "61840475d555g12/a18f06ffffff33b3f728801420800ca080ffb9999df0801420a00431d11531d31524af",
  "f420800f20f044f3b33f208004719f15ffd4f420f02420f024a08006bd9ffd35b1152c901424900cefd4ff",
  "359115f6bff624b00435df1537f3f724bf04249004ffffff24901f2f9004649f0f64d4442490f424f024a4",
  "900f75ff1ffdf99d6cf11464f10cffffff75f115fcf99cfffffffdf99d75ff1564ff0f64f10464ff4464ff",
  "1f64f10464f50464f54464f12464f124e4f10633ff3f31f11df9f01c23e22ea3e22f75d55df5c45c65e44c",
  "31d11d31d31d25ef0c21c00c21cf4c21c01f21c00f61c40c65d44c21c02c21f02ca1c00e"]

/-- Packed bitset 25 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask25 : Nat := sunMask% [
  "319ff5ffffff2a885420a84ca2aa6f319f55f08854f0a84435d95531db5d34af64208844208844208c5f60",
  "a84462aee764dc5f20886422fa6fa2aae6339f1ff1bf1f288f1fac8f8fa08f0f31bf5ff08f1f74ef4f31ff",
  "1ff1df1fffffff208f0f248f4f32af3f208f0f62af3f64df4feccfff30ff3fa48f1fbfbf37b1b115f8803f",
  "a0800ca0808g13/b0f006b1d115b1d315a4af14af8014a6a266a0803fa08f04e08424e4d44fa2a2f6a0f0a",
  "4ffffff319fb5ffffff38989d20888dff898f7199d5f0c8952fa89531db9731db95ffffff2488852288c52",
  "0889f65ccc5f88f8f64dcef319fb520faa5b0f887319fbd71b3bd2980fd6180aca1f1af75f5fdf3afbe21b",
  "2ac31d1fdb9dfbd25afac3191bd2180fc2180ff3195bd65c4ec75d5fd3f80ac65f4ecb191bf319f5f31b15",
  "f39917f31935fffffff31935ff1915f31b15f31d15fbfdbdff5bf5f73915f31915f7f915ff1915f739d5f7",
  "5d5ff31d97f31f97fb1915fb99fddb9b99dac889cffffffe8988fb9999dfaaabfa8b88dffffffb9dfbfafa",
  "f8db9999fa88fcca8889fbaf88cecccccecdcccecccecffffffa888df339f55bfb9fd2aa276b888cce4c44",
  "f3591d5f08154ffffff35d955ffffffacafec20ff446faf66ffffff2f844464d4f4ffffff60806424f064e",
  "888ceffffff75f5556cd55565df5ce4d55f77f555f4d754ffffff75f55575d75564ff5564d554ffffff6fd",
  "5fffddddd74d55566f77664d57464f5f5e4f7f63fdf5531f315ffccdd32d00fb0f0af31d5f5f0c81530f08",
  "531d11531d315f4ef0530c90530c04572e27f30c1f574c42574f45d72e2f7b8f8adb0c807g120/319f15ff",
  "ffff28841422a22eg13/88c9e62a22e31d115fffffff4bf042080046080e520881g13/64d45420812420f0",
  "24f08047319f1731bf9f28801620ef0ea0948f31ff17f0f8f6ffffff31d317b9dbbf24ffff339f1720f466",
  "20811f208f0660848664d6462fcf2620f066e4cf46319f1531f51529911c31900ca7900f319515f1911c21",
  "b004f1f19531d31527bf2465d44423b26621d41fa9f88cffffff6fd464219024ffffffaf988e319ff531b3",
  "f53993f73193fdbf9g10/1d3f533b3f533fff731f3f535bff5f1d3f575d7f53193ff3f93f77f97fd75d7f5",
  "75d7f531f3f5ffffff31ff1f31ff1f2f801f20bf4fa08f0f3f911ff0c01ff2a00f31d11f3fd31f24bf0f30",
  "800f2f806f20803f33b33f60a40f75d55f20822f20f06ff4c44fffffffbfb195a8f094f0c08cefc4cfb1f7",
  "95f0829fa0a086ffffffb1d397a4af84f191b5b191d5bf809fa8888ce086a4f5ddd5a080f4e0f0b4a48086",
  "31bf15f3b37728801420808da0f00f319115f08f153fb40431f115ffffffacaf8c258004f0904424801ff2",
  "80956fa40564df446080f426f024a1880675df5f31ff1538811fa8898dafc30f3591f5f889ff30a11c31d3",
  "1531d33524aff520b1042f81457fd57f3f8184608504ecffccffffff20f92fa0830f339f9533f1153bb33f",
  "33931dbf919ff3b115ffdf5533b91533f1953fd315f7bf1533b11533915533991f3391f5fbfd9d77d5553f",
  "913533f33ffffffff5df5ff1b11ff8801ff0800ff9999ff1911ff0801ff0a0fff1d11ff1f33ff5bf1fffff",
  "ffff804fff801ff0800ff0cf0ff4d6fff080fff4f22ff0810f33bfb7ffffff2aa2b626b2eeg14/a2f633b3",
  "b7ffffff33f3f7aebfaef2a2f722aaf622a3bf22a2a662a6a766f6f632a2a622f2a6e6e6e6ff9f55ffb155",
  "ffa276ff915dff80cffff555ff90f4ffa044ffd9ddffd357ffbf55ff88ccff8054fffffffff254ff8e44ff",
  "ffffffa06cfff664ff9557319f1f31b1153b911731911dffd55f31f115f19f1531b115bff99df1d71535bf",
  "15ffffff3ff37735911fb9999ff1b71fffffff31913533f1f5f19117319f1f31b11f28801464e6ecb1911f",
  "75f5d5f0801422f00effffffb9df9f26af85208004ffffffa98c9f60800461c414fddcccf0802f20f024g1",
  "2/31f3152f8414ad98fce5c44f31bf15f3a2b66ff44431fff531d3152fef0c65c4f421f04421929f21800f",
  "61840475d555g12/a38f06ffffff33b3f728801420800cf0a0ffb9999df4811420a20431f19531d31525af",
  "f420880f20f044f3b37f248004719f15ffd4fc20f02430f026a08027bf9ffd35b1152c903426940cefd4ff",
  "359315f6bff624b08435df1537f3f724bf04269004ffffff24901f2f9004669f0f64d44424b0f724f024a5",
  "900ff5ff1ffff99d6cf11464f50cffffff75fb15fcf99efffffffdf99d75ff1564ff0f64f10464ff4464ff",
  "5f64f11464f52464fd4466f12464f124e4f10633ff3f31f11df9f03e23e22ea3e32f75d55ff5c47c65e44d",
  "31d11d31f31d25ef4c21c02c61cf4d21c01f21c01f61d40c65d44c21c02c21f06ca5c40e"]

/-- Packed bitset 26 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask26 : Nat := sunMask% [
  "fffff7g11/5fffeg17/bg13/5fffbfdfffffdfffff7fffafffffeg13/7fffffffffbg11/af7g120/bfffbf",
  "ffff97g12/afff9g17/d7ffffd5bffff7efffffbffff7ffffffefffffffffdfefffffffffdfafffffeffff",
  "dg11/5fffffffffeddg29/5ffffd7ffffddg11/7ffffedg16/cffffeeffffffdffffe5fffef7bfffbf7ffb",
  "bf7fffff6ffeefaffbg38/7fffffaffaff6ffeffffffff7fffef7fffffbffbff6fffefffffbg125/ddbffb",
  "dffffeddffffffeffa9g13/efffcg17/afbfffffafffedeffedffffbcfeffecdefffcfefffedg12/7ffff7",
  "ffffff7ffff7bg34/5ffffffafffffbg10/7g12/6ffff5g12/2ffff5g16/df6ff7f76fffffefffdg10/7g1",
  "2/d5fff7f7eg10/7g16/dffff7f56ff7f7g17/7ffffff7fff77fffeff3fff2fbff3bg25/7ff377ffff2f3f",
  "fff7fff267fffffffff3fffffeeg10/ag11/eg122/7fff1dfffffffff65dg28/7ffff75dg18/6ff6ed6fff",
  "5g19/affbedfff76ffff27g16/6ffffffffeff6g23/7ffffffff6fffff7fffff6ff6fffff7ffffffffefff",
  "ff6ff6ffffffff6g21/dg11/3ffffb5g10/bff7fff55fffff57ffb557g17/7fffdffffbdfffffff7fff75f",
  "ffffdg10/bffffff57ffff7ffffff7g20/3ff7ffff7fffff7fffffdfffffdfffff77ff7f5fffffffff3fff",
  "ffffdfffffdfffffdg12/7fff3f3fff1f6fff5f2fff6fafff2g17/5fffff7fffffff2fff1fffffff2fff6f",
  "6fff3fffff7fffff6fffff5fafffef2fff6fffff7fffffffbffbdfeff6d5fffeag19/effff7g12/efff8df",
  "ffff7fffffffff29ffffadfeffeedffffd7effefdeff7fffff6b7fffffffff7f76ff6f5ffffffeffeg14/7",
  "ffff7fffffdffffffeffffdfffffffff6f76ff7fffff6ffeffefdeffff7fffffdeff7f5g16/37g16/ag17/",
  "7dfffff5ffff75fffffdffff67g10/7fffffefffffedffffedg10/2fffff3fbffff5g12/3fffffbff7dg24",
  "/53ff755ffff1dffffff3ff7557ffbg12/dd7ff7f7bffbfd3ff73g22/7g23/3g11/7fffff3g17/2fffff6f",
  "ffff2g11/6fffffafffff7ffffffffbg11/effeffefffeg37/afffefffffffefffffefffbffffeefeffeff",
  "eg20/effffff57ffff57fff6f7ffff7ffff7dg17/6fffffdffff75fffff5g10/eg11/75ffffecg11/effff",
  "f67fff7ff3fffff3ffb1fffff573fffbfffff5g29/577g17/7ffb7fffffdfffff5g13/7ffff7fffb37g126",
  "/3ff33f6ff67fbffeffeffe7g10/3g14/bffbff2g11/2ff2fffff2bffff27fffffff7ff77g139/bffffdff",
  "ffffeffffdaffeg20/efffddfffffffffbffbfffddbg11/effbdfffffffefffdfeffeddbffeffeffffdg10",
  "/dfffffdf6ff7f5eg33/dd7ffff7ffffdfffffffeffff76ffffffff7df6ffff57fffd5efffff6ff7f5fff7",
  "f73fff3g10/77f6fff6ffff72g10/7ff6fff4fffffffbff75fbfff4f3fff6f6fff5f7ff71ffff75f6fff6f",
  "7ff77fafffeffff76ffff77f"]

/-- Packed bitset 27 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask27 : Nat := sunMask% [
  "fffff7g11/5fffeg31/5g11/dfffff7fffefffffeg13/7fffffffffbg11/ag126/bffffff7g12/bfff9g18",
  "/7ffffd7bg11/bffff7g16/dg11/dfbg10/dg22/dg35/dg46/eg12/effffeffffffbg89/eg17/efffffbg1",
  "26/dfffffffffedg11/dg17/eg17/ag11/edg10/effffecdffffcg31/7ffff7g42/bg52/dg18/6ffff76g3",
  "4/7ffffffeg34/57ffff7g29/7fffeffffff6ffff7g36/6g10/677fffffffff7g156/7g10/67g29/7ffff7",
  "7g19/6ff6efeg33/effff67g16/6g11/7g38/7fffff6ff6g20/6ff6ffffffffeg33/3ffffb5g13/7fff77f",
  "ffff5ffff5g23/dffffbdfffffff7fff75g23/dfffff7ffffff7g23/7ffff7g17/dfffff7g15/7fffffffd",
  "g28/3f7fffff6fff5fefffefffff3g17/5fffff7fffffff7g11/efffef6fff3fffff7fffff6fffff5fefff",
  "ffefffefffff7g13/eff6g26/eg17/efffcg16/6dffffedffffeefffffdfeffeffeffffffff7g11/7f7g41",
  "/dg11/dfffffffff7f7g17/dfffff7g11/dg17/7g16/bg17/7dfffff5g11/dffff67g10/7fffffefffffed",
  "ffffedg10/efffff3ffffffdg21/7dg24/d7fff5fffffddg10/ddg16/dd7ffff7g69/7fffff3g17/2fffff",
  "6fffff2g11/6fffffeg138/57fffff7fff7ffffff7ffff7dg17/7fffffdg11/5g23/5g28/7ffffffff7fff",
  "ffffff5f3fffbfffff5g29/5f7g17/7ffb7fffffdfffff7g151/bff3ff7ff67fbfffffffff7g31/2g11/2f",
  "f2g11/27g10/77g151/effffdg28/ddfffffffffbffffffddbg27/dfefffddbffeffeffffdg23/dg34/ddg",
  "10/dg12/7g17/5fffff7g11/dfff7ffffffbg10/77fefff6ffff7bg13/6fff4fffffffbff77fbfff4fffff",
  "ff6fff5f7ff71ffff75fffff6f7ff77fafffffffffefffffff"]

/-- Packed bitset 28 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask28 : Nat := sunMask% [
  "g17/5g35/5fffbfffffffdfffff7fffag19/7g21/ag126/bffffff7g16/dg24/5g17/7g28/dg12/dg21/ed",
  "dg29/5ffffd7ffffdg12/7g22/cg17/edfffeffffffbf7g11/efffefag41/7fffffafffff6g11/7g17/eff",
  "feg132/dbffbfffffeddffffffeffadg13/efffcg17/bfbfffffafffedeffedfffffefeffecfefffcg24/7",
  "ffffff7g40/7ffffffbfffffbg10/7g12/7ffffdg17/dg18/6ffff7efffffffffdg23/d5fff7ffeg34/d6f",
  "f7g19/7g11/7g10/effff7g36/6g10/667fffffffff7fffffeeg160/eg56/effeefeg33/effffeg17/efff",
  "fffffeff6g23/7g14/7fffff6ff6g14/efffff6ff6ffffffffeg33/bffffb5g24/57ffbdf7g17/7fffdfff",
  "fbffffffff7fff7g17/bffffff57ffff7g59/77ff7f5g17/dg30/3fffffffff5fffffefafff2g17/5g13/2",
  "g11/afffff6fff3fffff7fffff6fffff5fffffffefffefffff7g13/effed5g24/eg17/eg10/7fffffffff6",
  "dffffeffeffeedffffdfffffffeffffffff7f7fffffffff7f7g35/7fffffdg11/dfffffffff7f7ffffffff",
  "f7fffffffdg17/dg53/dfffff5g11/dfffff7g23/dg29/dg21/7dg24/d7fffdg13/7ff77f7g17/7ff7g71/",
  "7fffff3g17/2fffff6fffff2g156/57fffff7g15/7dg17/6fffffdg11/5g23/7g23/effff7g18/77g10/5g",
  "29/df7g17/7ffb7g11/7g22/b37g129/3ff6fff7fbffeffeffe7g31/2g11/3ff3g11/2ffffffff7ff77g15",
  "1/effffdeffeg43/dg12/eg11/efffdfeg11/effffdg18/6ffff5g34/dd7g17/effff76ffffffff7ff6fff",
  "f57fffdfffffffeffffdg10/bg11/7fffffeffff7eg17/4fffffffbff7dfbfff4g11/5fffff1ffff77ffff",
  "f6ffff77g11/efffffff"]

/-- Packed bitset 29 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask29 : Nat := sunMask% [
  "g53/5fffbfffffffdfffff7fffbg19/7g21/ag126/bffffff7g16/dg23/d7fffff7g11/7g16/dg11/dg66/",
  "5ffffd7ffffdg12/7ffffeg17/cfffffeg11/edg10/bf7g17/ag41/7fffffafffff7g17/7g11/efffeg132",
  "/dbffbg14/effadg17/cg17/afbfffffafffedffffdfffffeffffecdefffcg19/7ffff7g12/bg34/5fffff",
  "fag16/7g17/5g12/effffdg34/dg23/d5fff7f7eg27/dffffffd6ff7f7g17/7g11/7g10/bffff7bg35/2ff",
  "ffff7fff667fffffffff7fffffeeg22/eg126/bg67/effeefffffdg29/effffeg26/effeg23/7g14/7ffff",
  "f6ff6g20/6ff6ffffffffeg33/bffffb5g24/5ffffd77g17/7fffdffffbdfffffff7fff75g16/bffffff77",
  "ffff7g59/77ff7f7g48/3g17/afff2g17/5g13/2g11/2fff7f7fff3fffff7fffff6fffff5fffffffefffef",
  "ffff7g43/eg17/effffdfffff7fffffffffbdffffadffffeedffffd7ffffffefffffffffb7fffffffff7f7",
  "g35/7fffffdg11/dfffffffff7f77ffffffff7fffffffdfffff7g11/dg17/7g35/dfffff5fffff7fffffdf",
  "ffff7g23/dfffffdg36/bfffffbff7dg25/3fffdfffff1fffffff3ff75f7g17/7ff7g12/bg58/7fffff3g1",
  "7/ag11/2g156/57fffff7g15/7dg17/6fffffdg11/5g22/75ffffeg18/efffffff3fffffbffbg18/5g29/d",
  "77g17/7ffb7g11/7g22/b37g129/3ffffffffbg35/bffbff2g11/2ff2g11/2g157/dg36/eg22/dg30/efff",
  "fdg11/dg10/dg47/dd7ffff7g17/77ffffffff7dffffff57ffff7g22/3g22/7eg17/4g10/7dfffff4g11/5",
  "fffff1ffff75fffff7g17/efffffff"]

/-- Packed bitset 30 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask30 : Nat := sunMask% [
  "fffff7g11/5g35/5fffffdfffffdfffff7fffafffffeg13/7g23/7g124/bfffffd7g16/bg17/d7ffffd7ff",
  "fff7g11/7g16/dg11/dg24/5g10/ddg29/7ffffd7ffffddg11/7ffffedg22/eg11/e5fffef7ffffbfffffb",
  "g83/eg17/efffffbg125/ddbfffdffffedg11/bg17/eg17/efbfffffafffedeffedfffffeffffecdefffcf",
  "efffeg25/7g47/eg47/3ffffdg16/dfffffff7g20/7g13/7fff7f7g28/dffff7f57ff7f7g28/77g10/6fff",
  "f7g36/6ffffff7fff677fffffffff7g17/eg138/5dfffffffff65dg28/7ffff77g19/6ff6ed6fff5g19/ef",
  "ffeffff76ffffe7g16/6g11/7g32/6g11/6ff6g20/6ff6ffffffff6g21/dg11/3ffffb7g10/bg13/5ffff5",
  "57g17/7fffdffffbdfffffff7fff75g16/bffffff57ffff7ffffff7g20/7ff7ffff7g11/dfffffdfffff77",
  "ff7f5g17/dfffffdg22/3f7fff1f6fff5fefffefffff3g17/5g13/7g11/efffef6fff3fffff7fffff6ffff",
  "f5fefffef6fff6fffff7g13/eff6g26/eg17/eg20/29ffffadffffeefffffdfeffeffeff7ffffffbg12/7g",
  "41/dffffffeffffdfffffffffef76ffffffffefffffefdfffff7g11/5g17/7g35/dfffff5fffff7fffffdf",
  "ffff7g23/dfffffdg42/bff7g26/3fff57ffffdfffffffbfffdg19/7ff7ffbffbff3ff73g46/bg17/bg17/",
  "afffffefffffeg17/ag138/77ffff57fff7ffffff7ffff7g24/dg11/5g22/75fffffdg17/77g16/7fffff5",
  "7bfffbfffff7g29/577g17/7ffb7g11/7g13/7ffffffffb37g126/bff37f7ff67fbg20/bg14/bffbff6g11",
  "/2ff2g11/2g157/dffffffeffffdg24/efffddg17/dg28/dfeffffdfffefffffffdg10/dfffffdffffff5g",
  "34/ddfffff7ffffdg12/7fffffffff7fffffff5fffff7fffffffff7f5g10/3g10/77fffff6ffff7g18/4g1",
  "0/77fffff4g11/5fffff1ffff75fffff6g11/effff76fffff7f"]

/-- Packed bitset 31 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask31 : Nat := sunMask% [
  "g23/dg23/7fffbf5fffbg13/5fffbg11/afffffef7fffeg11/bfffffag126/bffffff7g16/cg23/95g10/b",
  "ffffff5g16/dfffffefffffdg11/edg53/5ffff97ffffd7g10/85ffffeg11/efffffcfffffeg11/a5ffffb",
  "fffffbf7g11/efffffafffag13/6fffefbfffffbg11/3fffbfafffff3fffff3fffff7fffff7g15/eg132/d",
  "bff99g13/eff8dg13/effdcdffffffbfffffbfffbfbfff9fafffeffffcdfbffdcffffccdefffcg19/7ffff",
  "7g12/bffffdeg23/bffff5ffffffafffffbffffdfffff7ffffff3fffff6ffffdg17/5g24/effffdfffddg2",
  "3/d5fff7f7eg26/ddffffdfd6ff7f7g17/7fffffffff717g15/4ag16/5c5fff515fff7dfffff2ffffff5ff",
  "f4c5fffffffff5fffffcedfff55dg15/eag172/b9dg21/aefffffdg17/ddg10/edfffaeg25/affcg20/bff",
  "bffbffbffffffff3fffff2ff4ffbff9ff3fffffeffdff6ff6g26/7ffd77fffffffffbfdfff91g22/9fd7ff",
  "bd77fffff7fff557ffbf77fff5ffff9dfffffff7ffd75g16/bffffff53ffff7g11/dbg23/bg22/57ff7f5g",
  "17/d7ff7f7g11/5g12/3fff9g13/afffag17/cfffffdfffffff2g11/2fffff3fffff3fffff6fffefffffdg",
  "11/eg28/afdg18/eff5g24/b7ffffffbff8dfbff8dfeffeedfffdd7fffffffff7fffff2a77fff37fff3f7f",
  "ffffffffaffeffaag16/7f5fffbbdffffffefffbg10/6e57ffb3ffff3ff6ff665efffe7fffffffff3f5fff",
  "feg12/7g35/dfffff5fffff7g11/5fffff5g17/dfffffdg18/7ffffdffffdg16/5dg13/7fffffffffdd7ff",
  "fdfffff5fffffff7ff7ff7ffddffff5ffffffff7ff55g10/77g11/7g16/bffffffbg16/7fffff13ffff3ff",
  "ffff7g10/2effffc7ffff0efffffeg22/b3fbfffbg13/eg45/efffffffag14/eefeffeffeg14/bbffffeef",
  "ffff57ffff57g15/6cg16/74fffffdffff7dfffff5fffffdg16/75ffffeg17/767fff7ff3fff9fbff99g12",
  "/dffff5g28/7d73g17/3ffb7g10/77g18/7fff3373fff3f3fffbg10/effbff13g13/eff56g13/afffefbff",
  "fadffffffbfffbf7ff4ef6ff6f7fffdfdfffffffff5e5g15/33fffffffbffaffeffe7g25/3ff7ff2g11/2f",
  "f2ff7ffffffff2fffff6ff7ff77g144/dg12/effeg20/6ff7e7ffff757ff7ff7fffffffffefffffff7ffd7",
  "fffffff6fff6g16/565fff76g10/dffffffffeffffdg27/ddd7ffff7g17/77ffffffff55f6ffff57fff55f",
  "ffffffff575g27/efffff7g17/5g11/7g29/4fffffcfffff7g11/dfffffeff"]

/-- Packed bitset 32 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask32 : Nat := sunMask% [
  "g23/dg29/5fffbg13/5fffbg19/7fffeg17/ag126/bffffff7g16/dg24/5g17/5g41/dg53/5ffffd7ffffd",
  "g11/d5g22/dg18/dg10/bf7g11/efffffag41/7fffffafffff7g11/7g155/bffbg14/effadg13/efffdfff",
  "ffffbfffffffffbfbfffdfag20/edfeg23/7ffff7g12/bffffdg29/5ffffffbfffffbffffdg18/7ffffdg1",
  "7/dg24/effffdffffdg23/d5fff7f7eg34/d6ff7g19/7g27/7g18/ddfff755fff7dfffff7g10/6dg10/7ff",
  "fffefdfff7g17/eg266/effeg44/6ff6g14/efffff6ff6g26/7g20/b5g24/dffffff7fffff7fff557ffbff",
  "7fffdffffbg30/bffffff57ffff7g11/dg47/57ff7g19/dg30/3g17/afffbg17/dg13/2g11/3fffff7g11/",
  "6g52/dg21/7g25/7fffffffffbdffffbfffffffdg21/7b7fffffffff3f7g15/bbg16/7f5fffffdg21/7ff7",
  "ffb7ffff3fffffffdg71/dfffff5fffff7g11/5g23/dg29/dg21/7dg13/7g10/d7fffdg13/7ff7ff7g17/7",
  "ff7g65/7fffff7fffff3g17/2g11/2g32/bg17/eg68/effeffeg18/bffffeffffff57fffff7g15/6dg17/7",
  "fffffdg11/5g23/7ffffeg23/7ffbfffffbffbg18/5g29/d7g21/b7g11/7g22/b37bfffbf7g14/effbff3b",
  "g13/eff77g13/afffffbg15/bffff6ff6ff6f7g33/3ffffffffbffeffeffe7g31/2g11/3ff3g11/2fffff6",
  "ff7ff7g158/effeg20/6ff7f7fffffffff7ff7g17/7g11/6fff7g18/dg24/effffdg28/dd7ffff7g18/7ff",
  "ffffff7ff6ffff57g16/dg27/efffff7g17/7g11/7g29/6fffffefffff7g17/eff"]

/-- Packed bitset 33 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask33 : Nat := sunMask% [
  "g23/dg33/bg13/5fffbg11/ag11/eg11/bfffffag133/7g59/5g41/dg53/dg23/7g41/dg12/7g35/eg23/7",
  "fffffag23/7g149/bffbg17/ag19/dg18/bfffffag23/eg23/7ffff7g12/bffffdg36/afffffbffffdg41/",
  "dg29/dg33/7f7g36/6ff7g19/7g47/dg309/bg29/eg44/6ff6g20/6ff6g26/7g20/bg32/7fffff7ffff57f",
  "fbg11/bg37/57ffff7g11/dg47/57ff7g20/7ff7g13/dg12/3g53/2g11/3g68/bfdg47/7fffffffffbg35/",
  "3f7fffffffff3f7fffffffffbfffffbg19/dg39/bg23/bg67/7g11/7g48/7ffffdg21/7g26/7g17/7ff7g6",
  "5/bg29/7fffff3g29/ag29/bffbg110/bfffffefffffff7g114/bfffffbffbg50/bg56/3f7bg26/bg14/eg",
  "17/afffffbg20/eg50/bg41/2g11/bg23/7g286/dg30/7ffff7g53/dg33/7g29/7g29/eg11/7g17/eff"]

/-- Packed bitset 34 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask34 : Nat := sunMask% [
  "g51/bfffffbg13/5fffbg11/afffffefffffeg11/bfffffag301/7g11/7g41/7g12/7g41/bg17/3fffffaf",
  "ffff3fffff3g11/7g148/dfffdg17/8g17/dg14/bfffffbfffffag11/bffffffffcfdeg23/7ffff7g12/bf",
  "fffdg24/bg11/afffffbffffdg12/3fffffeffffdg17/5g33/dg29/7f7g27/dfffffdfd6ff7g19/7g95/df",
  "ffffdg189/bg23/bg25/dg11/dfffbg29/cg26/bffbg14/2ff4ffbff9g14/6ff6g26/7ffdg41/9ffffffff",
  "7fffff7ffff77ffbff7ffffffff9g37/77g41/bg22/77ff7g20/7ff7g13/7g12/7g53/2g11/3fffff3g62/",
  "bfdg21/dg25/7ffffffbff9g17/dg11/7ffffffff7ffff7fff7g11/bfffffag23/bffffffffeg14/eff7ff",
  "ffffffbffeffefdeg14/3f5g65/7g11/7g48/7ffffdg21/5g26/7g17/7fffff7ffdfffffdg23/7g29/bg35",
  "/3g23/dfffff8g32/bg89/effeffeg14/bfffffeg115/7ffffffbg22/dg33/7f7bg52/7fffbf7bg26/9g14",
  "/effdg14/ag17/bffffffffcffeffefffffdg38/bg41/2g11/2g23/7g272/dg13/dg30/7ffff7g18/7ffff",
  "ffffdffeffffd7ffffdg45/7g17/dg11/7g29/cfffffdg17/dfffffeff"]

/-- Packed bitset 35 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask35 : Nat := sunMask% [
  "g47/7fffffffffbg13/7fffbg19/7fffeg17/ag126/bg23/dg23/dg18/7g28/dg66/7ffffdfffffdg12/7g",
  "22/cfffffeg11/e5g10/bf7g21/ag17/eg19/7fffbfafffff7g17/7g15/eg132/dbffbdg16/adg17/cffff",
  "fffbfffffbfffbfbfffbfafffffffffdfffffeffffecdefffcg19/7ffff7g12/bffffdg36/afffffbg23/e",
  "ffffdg17/5g29/dffffdg23/dffff7f7g35/d6ff7f7g17/7fffffffff71g16/7bg17/cffff75ffff7dffff",
  "f2ffffff7fffffdfffffffff7fffffeedfff75dg213/effffffdg30/dfffeg29/eg44/6ff6g20/6ff6g26/",
  "7g20/b5g25/7ffbd77fffff7fff777ffbff7fff5ffffbffffffff7fff77g16/bffffff77g64/77ff7g37/7",
  "g12/3fff9g17/ag17/cg13/2g11/2fffff7g15/efffffdg11/eg30/dg21/7g24/b7fffffffffbfffffbfff",
  "ffffdfffff7fffffffff7ffffffb7fffffffff3g17/ag17/7f7g12/eg14/6ff7ffbfffff3ffeff6f5effff",
  "7fffffffff7f5g65/7g11/7g23/dfffffdg18/7ffffdg21/7dg13/7g11/7fffffffff5fffffff7ff7ff7ff",
  "fdg13/7ff77g10/77g11/7g40/7fffff77ffff3g24/7ffff2eg29/7fbg63/efffffffag17/effeffeg15/b",
  "ffffeffffff57ffff5g17/cg17/6fffffdfffffdfffff5g23/7g23/67ffffff3fffffbffb9g12/dffff5g2",
  "8/7d77g21/7g10/77g22/b37bfffbf3g20/33g13/eff76g13/afffefbfffag11/bffff6efeff6f7g15/7e7",
  "g16/3fffffffbg41/2g11/2g172/dg54/7g17/7fff7fffffffefff6g17/65g29/dg28/df7ffff7g18/7g11",
  "/effff57fff55g45/7g17/7g11/7g29/6g29/eff"]

/-- Packed bitset 36 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask36 : Nat := sunMask% [
  "3ffffdg12/bfffffbfffff7g17/bfffffbg11/7ffffd3fffff3g14/effeffeg11/efffffeffbg17/bfffff",
  "efffff3g11/7fffffbg17/afffffafffff3fffffbg11/eg94/6g17/6fffffeg17/6g36/7g16/7g11/7ffff",
  "ff7ffff57fffff7fffff7ffff5ffffff7g16/5fffff7ffffff7ff7g11/dffaff7fffff7ffffffff3ff6ffb",
  "ff5ffffffff2fffff3fffff2ff4ff3ffdff3fffffeffcff7ff7g11/4ffffffff3fffff7ff5ffffffffbg11",
  "/3g11/bffdg20/7ffffffffdg20/7ff5g11/dffffffffbffffdfffdg14/effeg17/cg14/afffffbfffffaf",
  "ffffbffdffbffefcffffffeffcfeg18/7ffff7g12/bffdfdeff7ff3ff7g14/bffdffffffffafffffaffffc",
  "g12/3ffff6effdfcg15/5f4fffdg11/5g13/deg26/5fffffff7g21/dfffffffdfffdfd6ff7f6fffffffff5",
  "f5g11/5fff7g11/dg23/5g11/7g13/5fff4g13/dfffcfdfff4fdfffffffffcfdg126/bffffdg60/bffffcf",
  "ffeffbg20/efcfffffffffefcfffeg20/bfffffaffeg20/bff7ffbfffff3fffff3fffff2ff6ff3ffdff3ff",
  "ffeffffff6ff6g26/7ff5ffffffffbffdffbfffff3g20/7ff3ff7f73g10/73ff7ff7fffffbg11/7ff7f7g2",
  "3/7g18/bg23/bg11/bg10/7fff7g23/7f7fffffffff7f7g12/7g17/efffff3ff7g11/6g14/3fffff3fffff",
  "2ff4ffbffdff3ffffffffcfffff5g11/4fffffcg25/dfff7g14/bff5g25/5bff5ffbffdffbg10/dfffdg11",
  "/5fdffffff7ffff5fff7g13/deff7fffff7g11/7f7g12/eg14/6ff7ffffffffeffeffefd6ffff6ffffffff",
  "f6f4fffff77fffff7g17/eff7ff7ff7g14/bff7ff3ff7f7ffffff3ffff42ff7fffffdff3ffff4effdfdeff",
  "ffcg18/3ffffdg12/bfffffbff7fffff7ffffffff3fffffbffdff3ff7ffffffff7ffffd3fffff3ffdffbff",
  "ffdg21/7g17/5g11/dg11/7g11/4fffff5fffff7g23/dfffffeg29/dffbg41/bg17/ag11/afffffbg11/ef",
  "feffeffefeg15/eg49/7g23/cg17/5fffffcg17/6ffffff3g22/dffffff3g11/3ff5f7bffdfffff7f73g50",
  "/5fdfffdf7bfffff7ff7g13/dbff7ff7ff7ffffffffaff4feg12/afffff2ffffcffffffbffffffffefeeff",
  "efefffcfcfffffffff4f4g24/bg11/3g11/6ffff6ffffffbfffff2g17/7fffff3fffffeg154/d7ffdg11/d",
  "g32/7ffff77fffffeffffeffffff7g11/eg20/cf4fffdg11/dg11/dfdffffff7g23/7ffff7g12/efffff7g",
  "11/effffe7ffdf4g45/7fffff7g11/4fffffdfffff7g29/efffffdg17/cfffffcff"]

/-- Packed bitset 37 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask37 : Nat := sunMask% [
  "g93/efffffeg11/eg80/efffff7g17/eg94/7g119/7g41/5g12/7ff7g11/dffaff7g17/efffff5g14/3fff",
  "ff2ff4ff7ffdff3ffffffffcff7ff7g11/4ffffffff3ffffffff7g56/7g29/7ff7g25/dg18/effeg17/dg1",
  "4/bfffffbfffffafffffbffdffbg11/eg23/7ffff7g12/bffffdeg35/afffffbg17/3fffffeffffdg17/5g",
  "15/5g13/dg35/7g33/dfd6ff7f7g27/7g35/dg11/7g13/7fff4g17/cfdfff4fdg213/effbg22/dffffffff",
  "fefdfffeg26/effeg23/7ffbfffff3fffff3fffff2ff6ffbffdff3g11/6ff6g26/7ff5g11/dg29/7ff7ff7",
  "f77g17/7g17/7ffff7g23/7g65/7fff7g23/7g13/7g12/7g17/eg35/3g11/2fffffbfffff3g58/dg21/dg2",
  "5/7ffffffbffdffbg10/dfffdg11/7ffffffff7ffff5g17/deg35/eg14/eff7g11/effefdeffff7fffffff",
  "ffef5g33/7g23/7fffff7f7g11/7fff7g17/dfdfffffdg18/3g17/bfffffbff7g23/dff3ff7g14/3fffff3",
  "ffdffbg26/7g29/dg35/7g23/dfffffeg92/eg11/eg17/efffffeffeg17/eg115/7ffffff3g22/dg21/dg1",
  "3/73g52/dfffff7bfffff7g17/bff7g14/effeg14/afffffbg11/bffffffffeffeffeg17/6f7g24/bg35/b",
  "fffff2g184/dg15/dg32/7fffff7g17/7g11/eg20/cf5g15/dg11/dfdg30/7ffff7g36/7ffff7g45/7g29/",
  "7g35/dg17/dffffffff"]

/-- Packed bitset 38 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask38 : Nat := sunMask% [
  "g71/dg21/efffffeg11/efffffeffbg17/bg29/bg17/bfffffbg11/bg11/eg202/7g53/7g12/7ff7g11/df",
  "ffff7g20/bff5g14/bfffff2ff4ff7ffdff3ffffffffcff7ff7g11/4ffffffff3fffff7ff7ffffffffbg10",
  "1/bg26/eg17/dg20/bfffffafffffbffdffbffffdffffffeg23/7ffff7g12/bffffdg24/bg11/efffffbff",
  "ffdg12/3ffff7effffdg17/5g15/5g49/7g29/dfffdfd7ff7g91/dg17/dfffffdfffffdg11/dg201/effbg",
  "22/dfffffffffefdfffeg29/eg38/bfffff2ff6ffbffdg14/6ff6g26/7ffdg50/7g11/3fffff7fffffbg83",
  "/bg26/7g23/7g26/7g53/7g11/3ff5ffbg14/efffff7g11/4fffffeg25/dg21/dg25/dfffffffffdffbg14",
  "/dg20/7ffff5g21/7g47/eff7g11/effefdeg14/6f5fffff7g27/7g23/7fffff7f7g15/7fffffdfffffff7",
  "fffdg26/7g26/7g23/dg19/d7fffff7ffdfffffffdg21/7g53/dg11/7g23/dfffffeg104/ag17/efffffeg",
  "94/dg17/5g23/7ffffffbg22/dg21/dg11/7f7g60/bg41/effdg14/eg17/bffffffffeffeffefffffdg11/",
  "cg26/bg23/eg17/6g17/7g290/dg11/dfdg35/7g18/7g11/efffff7ffffdg45/7g29/7g29/efffffdg17/c",
  "fffffeff"]

/-- Packed bitset 39 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask39 : Nat := sunMask% [
  "3ffffdg18/bg46/d3fffffbg14/effeffeg11/effffffffbg23/eg41/efffffbg11/bg11/eg118/eg17/eg",
  "65/7g18/7g17/7g16/7g12/7ff7g11/dffeffffffff7ffffffffbffefffff5ffffffff7fffffbfffff2ff4",
  "ff7ffdffffffffefffff7ff7g11/5ffffffff3g17/bg23/bg77/bg23/effeg17/dg20/bfffffafffffbfff",
  "ffbffefcffffffeffcfeg39/dfffff7fffff7g17/dg19/cg12/7ffff6fffffcg15/df4fffdg11/5g49/7g2",
  "9/dfffdfd7ff7f7fffffffff5f5g15/7g47/7g13/dfff4g13/dfffcfdfffffdfffffffffcfdg192/bffffc",
  "fffeg23/efcfffffffffefcfffeg20/bfffffaffeg38/bfffff2ff6ff3ffdg14/6ff6g26/7ff5ffffffffb",
  "ffdffbg26/7ffffffff7g11/3ff7ff7fffffbg14/7f7g93/7g23/7g86/bfffffbffdffbffdg11/cg17/cff",
  "fffcg25/dg18/bffdg25/dfffdfffffdffbg14/dg20/7ffff5g18/eg50/eff7g11/effefd6ffff6fffffff",
  "ffefffffff77fffff7g17/eff7fffff7g23/7f7ffffffbffffe2ff7ffffffff3ffff6effdffeffffeg18/3",
  "g17/bffffffff7fffff7ffffffffbffffffffdfffff7g14/3fffff3ffdg29/7g17/5g23/7g11/cg11/7g23",
  "/dfffffeg29/dg62/eg11/eg23/effffeg89/cg17/5fffffeg17/6ffffffbg22/dg18/bffdg11/7f7g51/d",
  "fdfffdffbffffffff7g13/dbff7g14/bffdg32/bg20/dg11/5g26/bg23/eg17/6g17/7fffff3g176/dg37/",
  "77fffffeffffeg39/cf4fffdg23/dfdg35/7g36/7ffdf5g45/7fffff7g11/efffffdfffff7g29/efffffdg",
  "17/cffffffff"]

/-- Packed bitset 40 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask40 : Nat := sunMask% [
  "fffffdg87/efffffeg11/effffffffbg29/3g41/bfffffbfffffbg130/eg17/eg36/7g35/7ffff7ffffff7",
  "g17/7g16/7fffff7ffffff7ff7g11/dffeff7fffff7g11/efffff5ffffffffefffff3fffff2ff4ff7ffdff",
  "3g11/7ff7g11/4ffffffff3g17/bg11/7g14/dg20/7g29/7ff5g11/dffffffffbg23/effeg17/dg14/efff",
  "ffbfffffafffffbffdffbg11/effdfeg18/7ffff7g15/dfdfff7ff7ff7g17/dg32/7ffffefffffcg15/df4",
  "fffdg25/dg27/5fffffff7g21/dfffffffdfffdfd7ff7f7fffffffff5f5g11/5fff7g47/7g13/7fff4g13/",
  "dfffcfdfffffdg138/bffffdg60/bg11/bg22/cg11/cg24/bfffffaffeg23/7g14/bfffff2ff6ffbffdg14",
  "/6ff6g26/7ff5ffffffffbffdffbfffff7g20/7fffff7ff7g17/7fffffbg110/7g23/7g50/bg14/eg26/af",
  "ffffbg14/cfffff7g11/4fffffcg25/dg21/dg35/dffbg14/dg11/dfdffffff7ffff5g17/deg50/eff7fff",
  "fffffeffeffefdeffff6fffffffffefffffff77fffff7g17/eff7ff7ff7g23/7f7ffffff3ffff62ff7ffff",
  "ffff3ffffceffdfdeffffcg18/7g17/bfffffbff7fffff7g17/dfffff7g14/3fffff3ffdg29/7g29/dg11/",
  "7g11/dg11/7g23/dfffffeg29/dg62/eg11/eg23/effffeg89/eg17/dfffffeg17/6ffffff3g22/dffffff",
  "3g14/dg13/77g50/5fdfffdffbfffff7g17/bff7ff7ff7g11/dg20/3g11/bg20/dg11/5g26/bg11/7g29/6",
  "g17/7g182/dg37/77fffffeffffeg18/eg20/cf4fffdg23/dfdg35/7g36/7ffff7g45/7fffff7g23/7g35/",
  "dg17/dfffffdff"]

/-- Packed bitset 41 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask41 : Nat := sunMask% [
  "ff9ffdffffffffcefdf3bffffbbafff7bfffff9bffffeefdffdbfdffdffdfdeffdf3eefffb8afff7g11/3f",
  "ffff5dg10/3fefff7affffb9fffffffff6cff5fff9f9ffbbf6f73bf7fff9f1f75ff4f77ff3fffdf3ffffff",
  "fe2ff2feebf6f7bff3ffbdfdff3bf3fe4df4fffffff72ff3ff49f1fffbf3ff1bf1ffccf7ffb9f9ffbffbg2",
  "1/df37ffdf17fffff7ffeff7feaf77f1ff3ff29f5ff19f37fcdf5g11/b7ffffff75fff5ffffff7efeddg10",
  "/ef77fffffffedf6feed5ffffd7ffffddffffff66eef7eeefcf77ffff7dffddfdffcf64ffefffffff6ffee",
  "5f5ffd7b1ffbf79f3bf6dc6ff7fdbbfabf3aff7f7ffffffbf75feef7fd3ffffdfbfe7efef3bffbf2bf2ff7",
  "5f7ff31f7fff5d6ef75f7ffffffffeff6eff1dfbf33bf7f31b37f7ff77ff39fdg15/935ffdffdffdfbdfbf",
  "dbdffdff7f73f37fffffff7fffdff99f5ff39f7f75d7ffffffff31ff7fffff5fbf9fddbdbbddefdeddffff",
  "ffefbabfbfbbbffffffffdffddg12/efffefbffbbfaebfcdbdfb9fbeffefecdecdeddfcdg13/c9fdf33bf5",
  "5ffffff7ee77fbb9bddeff76f37f3g14/75fb55ffffffecefedffffff6faf67ffffff3fa77fefd7f5g12/2",
  "4f765f88bcffffffff5ff5deeffff77dfddefff7f77ffffffd77ffffffff5f755ffdff5ecfffdg12/7ffff",
  "ffddfddf4d75566f777ffffff66f7f5g11/7f3f73fffeffff3ffbffbf3bg10/b3ff7feeffbfbbffff337fe",
  "ef6ffaebf7fff267fffffff2e3fff6f627fefeg17/e6g121/b99f9dffffffecdeddbbbbbg15/9f9ffffeef",
  "fbfbbg12/daefaafeabeefb9fb9g13/ecfeddffffffaffeadfdfecf7fdff7ffffff6ce6f777ffffeff6fff",
  "7fffffffeffffffff77f7f7ffdfff64fffff7fff76ef6fff5f7ffffffffecd6f764d6ffffffff64fffffcc",
  "ff7ffffff31f7fdfdd75d3b9b9dbfbb3f33bfffffd31ffffffff1f395ffd75577fff5g12/31ff1fb9fbfdf",
  "fffff7fdf75g14/9f9fff9ff5f1bffdfddff7f3fffdffbg11/d7fffffff7fbfffffff7f5f7fff5fbf7f7ff",
  "d7f5f7f7g10/9ffdf5d7fdfffffff7f7f5ffffff33ff7f39ff1f6fc65f33bfdfabff2f3fbf3fffd67ff7fe",
  "5fffdbbf3fd31f75ff7ffbf3bf2f826f3ff73f33b37ffbb62fffd75fffffff2ff66ff5ce5g13/ecf6d5f3f",
  "bfdffffffbff7bfffbeffe5eef7ffffffbfffffe4eff5f3f3bfbbb3d5bff39fb8aadde8beadf5ffd5fffff",
  "fe4f6f5f4afa771fff5f3bbff6cdef5f39bfdebfbfff3bbffff9ffffffff5fffbfdffffffeefffdfffffff",
  "a9af575fbffff9afdefbef5e6fff7fffffff6feffffdff7ffffdf31ff9d7df77fbffb9faff32f77g14/5d7",
  "1f315fff33565fff523f3272ff3457fff7f3ff3cde9f705edffcdffffff21ff2ff1fb0f33fff7ffffff7ff",
  "7ff33ffffbff7bff7f77g16/bbf3ff717f7ff77fffff73bf75733fb1f3ffbffffffff77f7dfffffff33f73",
  "ffffffff5df5ff1bf5ffcc77ff39bdffffffff3b3ffff92dff5effffff35ffff37ffdg13/a4ffff35ff082",
  "4ffffffff4dg10/4fe6ff0ff4fb3bfbfffffff6ee6ff77g22/77g10/3ff7ffeefffff2e2ff2abaff73ffbf",
  "72a2efe2bfafe6f6g15/eeeffffdfffffff5fffe677ffdfdffff6effff77fffd7ffffee47ffdfdfffd757f",
  "fff77ffeeeffff657fffffffff75fffdecg16/e67ffdff731fffffbfb9dfff777bbffbdfff77f3ff33ffff",
  "f5ff5ff55fffb9dffff157fff75g12/37f33ffffffff1f71g13/7ff7fdf3fb17g126/b9f31defc655bf9ff",
  "dffffff33ff3fffbabf7ffe45f9fffdbfdb9d6feffdffffff2bf2c5f1f39f7982cff99e8dg19/38g125/df",
  "fdfdfffdecdefdffdfdg19/edffddg13/dfffdeffeg17/effeedfdfecdffdfffffffcfefdfffffff5ffdff",
  "ffb9d7dfff5f7ffbdffffff7ffbg15/dfb9d7fffb7ffffff7ff3bffffff7f5ffdf75f3ddfffff777fff7g1",
  "3/dffdff3ff3ff9fbdffff77ffffffffbf36ff7f77ffff77ff5ef4ff1fb1ffff31ff5ef6ff7f32ffbef4ff",
  "1ff1ff1e75ffff73g14/3f76ff5ef4f"]

/-- Packed bitset 42 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask42 : Nat := sunMask% [
  "ff9ffdffffffffcefdf3bffffbbafff3bfffff9bffffeefdffdbfdffdffdfdeffdf3eafffb8afff7g11/3b",
  "ffff5dg10/3fefff3affffb9fffffffff6cff5fff9f9ffbbf2f73bf7fff9f1f75ff4f73ff3fffdf3ffffff",
  "fe2ff2feebf6f7bff3ffb9fdff3bf3fe4df4fffffff72ff3ff49f1fffbf3ff1bf1ffccf7ffb9f9ffbffbg2",
  "1/df37ffdf17fffff7ffeff7feaf77f1ff3ff29f5ff19f37f4df5g11/b7ffffff75fff5ffffff7efeddg10",
  "/ef77fffffffedf6feed5ffffd7ffffddffffff66eef76eefc777ffff75ffddfdffcf64ffefffffff6ffee",
  "5f5ffd7b1ffbf79f3bf6dc6ff7fdbbfabf3aff7f7ffffffbf75feef7fd3ffffdfbf67efef3bffbf2bf2ff7",
  "5f7ff31f7fff5d6ef75f7ffffffff6ff6eff1dbbf33bf7f31b37f7ff77ff39fdg15/935ffdffdff9fbdfbf",
  "dbdff5ff7f73f37fffffff7fff5ff99f5ff39f7f75d7ffffffff31ff7ffffb5fbd9fddbdbb9defdeddffff",
  "ffefbabfbfbbbffffffffdffddg12/efffefbffbbfaebfcdbdfb9fbefbefecdecdeddfcdg13/c9fdf33bf5",
  "5ffffff7ee77fbb9bddeff76f37b3g14/75fb55ffffffecefedffffff6faf67ffffff3fa77fefd7f5g12/2",
  "4f765f88bcffffffff5ff5deeffff77dfddefff7f77ffffffd77ffffffff5f755ffd7f5ecfffdg12/7ff7f",
  "ffddfddf4d75566f777ffffff66f7f5g11/7f3f33fffeffff3fbbffbf3bg10/b3ff7feeffbfbbffff337fe",
  "ef67f2ebf7fff267fffffff2e3fff6f627fefeg17/e67g120/b99f9dffffffecdeddbbbbbg15/9f9ffffee",
  "ffbfbbg12/daafaafeabaefb9fb9g13/ecfeddffffffaffeadf9facf7ddff7ffffff6ce6f777ffffeff6ff",
  "f7fffffffeffffffff77f7f7ffdfff64ffff77fff76ef6ff75f7ffffffffecd6f764d6ffffffff64fffff4",
  "cff7ffffff31f7fdfdd75d3b9b9dbfb33f33bfffff931ffffffff1f3957fd75577fff5g12/31ff1fb9fbfd",
  "ffffff7fd775g14/9f9fff9ff5f1bffdfddff7f3fffdffbg11/d7fffffff7fbfffffff7f5f7fff5f3f7f7f",
  "fd7f5f7f7g10/9ffdf5d7f5fffffff7f7f5ffffff33ff3f31ff1f6fc65f33bfdfabbf2f3fbf3fffd67ff7f",
  "e5fffdbbf3fd31f75ff7ff3f33f2f826f3ff33f33b37ff3b62f7fd75fffffff2ff66ff5ce5g13/ecf6d5f3",
  "fbfdffffffbff7bfffbaffe5eef7ffffffbffbffe4eff5f3f3bfbbb3d5bff39fb8aadde8beadf5ffd5ffff",
  "ffe4f6f5f4afa771fff5f3bbff6cdef5f39bfdebfbfff3bbffff9fff7ffff5fffbf5ffffffeefffdffffff",
  "fa9af575fbffff9afdefbef566fff7fffffff6feffffdff7fdffdf31ff1d7df77fbffb9faff32f77g14/5d",
  "71f315fff33565fff523f3272ff3457fff7f3ff3cde9f705edffcdffffff21ff2ff1fb0f33fff7ffffff7f",
  "f77f33ffffbff3bff7f77g16/bbf3ff317f7ff77fffff73bf35733fb1f3ff3ffffffff77f757ffffff33f7",
  "3ffffffff5df5ff1bf5ffcc77ff39bdffffffff3b3ffff925ff5effffff35ffff37ffdff7g10/24ffff35f",
  "f0824ffffffff4dg10/4f66ff0fb4fb3bfbfffffff6ee6ff77g22/77g10/3ff3ffeefffff2e2ff2abaff33",
  "ffbf32a2efe2bfaf66f6g15/eeeffffdfffffff5fffe677ffdfdffff6effff77fffd7ffffee47ffdfdfffd",
  "757ffff77ffeeeffff657fffffffff75fffdecg16/667ffdff731fffff9fb9dfff777bbffbdfff77f33f33",
  "fffff1ff5ff55fffb9dffff157fff75g12/37f33ffffffff1f71g13/7ff7f5f3fb17g126/31f31d6fc655b",
  "f9ffdffffff33ff3fffbabf7ffe45f9fffdbfdb9d6feffdffffff2bf245f1f39f31824ff99e8dg19/38g12",
  "5/dffdfdfffdecdefdffdfdg19/edffddg13/dfffdeffeg17/effeedfdfecdffdfffffffcfefdfffffff5f",
  "fdffffb9d7dfff5f7ffbdffffff7ffbbg14/dfb9d7fffb7ffffff77f3bf7ffff7f5ffdf75f3ddfff7f777f",
  "ff7g13/dffdff3ff3ff9fb9ffff77ff7fffffbf32ff7f77ffff77ff5ef4ff1f31ffff31ff5ef6ff3f32ffb",
  "ef4ff1ff1ff1e35ffff73g14/3f76ff5ef4f"]

/-- Packed bitset 43 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask43 : Nat := sunMask% [
  "g17/dg35/dfffffdfffffdfffffffffag168/7fffff5fffff7g35/77fffff7g11/7g16/5fffff7fffffdg2",
  "4/5g10/ddg29/7ffffd7ffffddg16/cg23/eg11/e5fffff7bfffbf7fffbf7fffff7fffffbffbbg11/bg25/",
  "7fffbf3ffaffffffff7g11/7g15/efffffff7fff7fffffff7fff7g23/dg17/dfffffff7fff7g17/7fffff7",
  "f7ff7ffffffff7fff7fffff7fbfffddbfffdfffffdg11/bg31/efffefbfffbfafffedffffffbfffeffffec",
  "defffcdg18/3g11/7ff7g11/7g25/dffffffeg23/3ff7fffff7fdg12/2ff7fdfffbg12/dfffffff7g20/7g",
  "11/7f7fffff7g28/dffff7f5g34/3g11/bffff3bg11/3g23/effffff7fffaeg10/3fffff667g148/9dg10/",
  "ddbfffbg17/9g25/afffafeffeeg19/efffddffffffafffaffffeg14/6ff7g11/7g32/6g11/6ff6g17/eff",
  "6ff6ffffffff6g27/dd7fffbffffbg11/b1g11/d5ffff557ffffdg21/bg30/bffffffdg53/dfffffdg11/d",
  "g17/dfffffdg11/dg10/7fbfff1feff75fbfffdfbfff3g10/77fffff5fffffffbff35fffff7fffffffafff",
  "6g10/37ffff66ffff75fffffffafff6ffffe7g138/7g35/dg11/dfffffffffef7fffffffffefffffefdg30",
  "/3fff9g13/bfffbg17/5dffff55ffff756ffffdafff272g11/7fffcfffff45efffedffffff2fff2fffff3g",
  "19/3fffffbff7g26/3fff5fffff7fffffff3ff75fffffffbg11/7ff7ffffffff3ff73g46/bg17/bg17/ag1",
  "1/eg272/3ffffffffbbfffff77bfffbfffff7g11/5ffffff5g10/577ffffdg42/7ffffdfffb37g126/bff3",
  "3fffffffbg20/bbg13/bffbff6g11/2ff2f7fffffffffag157/dffffffeffffdffffdg19/efffddg17/deg",
  "20/effffffdfeffffdg11/dg10/dfffffdf7ffff5g34/dd7ffff7ffffff7g17/7ff7dfffffff7ffff7g22/",
  "3g10/77g10/37g10/77fffff4fffff7ffff37fffff6fffff2fffff5g10/75fffff7g16/76fffff7f"]

/-- Packed bitset 44 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask44 : Nat := sunMask% [
  "g53/dg11/dg178/3fffffdg17/bg23/77ffffdg12/7g16/5fffff7fffff5g47/eg18/7ffffd7ffffdg12/7",
  "ffffeg17/cfffffeg11/e5fffff7bfffbf7ff7g14/aff7ag11/bfffffeffff7g14/7fffbf2ff6ff7fffff7",
  "ff7fffff7ff7ff7ffffffffeff7efffffff7fff7g41/dg19/7fff7g11/dg11/7f7ff7ffffffff7fff7ffff",
  "f7ffffffdffffdg13/effeg18/dg13/efffefbfffbfafffefffff9fbfffeffffecdefffcg19/7ffff7g12/",
  "bg34/7ffffffeffffdg18/3g10/5g12/6ffff5g16/dg11/dfeg14/7g12/d5fffff7g18/7fffffffffdffff",
  "ffd6ff7f7g27/77g11/bfffffbg11/3fffffeg10/7ffffff6ffffff7fff667g15/667fffeg17/eg122/bff",
  "f9dg34/9g31/effeefffff9g13/efffddg11/dfffeg26/effeg23/7ffffffff6g11/6ff6g20/6ff6ffffff",
  "ff6g17/7ff7g12/9fffff7g10/71g10/7dffff7d77g17/7fff5g13/7fff77g16/bffffff7g33/7fffffff7",
  "g23/7fff7f7g33/7f7g12/7fff5g11/dfafff2g11/7fffff5g11/df7g11/2ff67f7fff3f3ff77ffff66fff",
  "f75fffffff6ff76ffffeg44/eg17/effffdffffbg11/9fbffedffffeedffffd7ffffffeff7f7ffffff7fff",
  "f5g18/eg22/7fffffdffffffeffffdfffffffffef57ffffffffefffffef5effff7g71/5fffff7fffffdfff",
  "ff7fffff7g17/5fffffdg18/3g17/bfffffbff7g26/3ff7ffffff7fffffff3fff5f7fff5fbg11/7ff7g11/",
  "73g11/7g34/7g11/77ffff7g18/6fffff7ffff6eg29/7fbg59/eg11/eg21/efeg20/eg12/5g11/dffff7g1",
  "1/7ffffff6fffffdffff7dfffff7g22/75ffffeg18/67ffffff3fffffffffdg17/7g11/5ffffff7g10/d77",
  "ffffdg16/7g10/75g13/7ffffdffff37g129/77fffffffbg21/bg13/bfffff6g14/6f7fffffffff6fffffe",
  "g151/dg59/deg29/effffdg11/dg10/dfffffdg41/dd7ffff7g17/7g10/dffffff77ffff7g22/3g22/7eg1",
  "7/4g10/7dfffff6fffff2fffff5fffff1ffff75fffff7g16/76fffff7f"]

/-- Packed bitset 45 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask45 : Nat := sunMask% [
  "fffffdg53/dfffffdg45/eg36/6f7fff7fffff9f7fff4fffff3g17/2fffff6g11/dg11/5g17/dfffff7fff",
  "ff5g47/dffffff7fffff7g16/5g11/5g12/7g34/ef7fffffffffdffffedg11/ddffffff6ffff7ffffcffff",
  "fff7fffddffffff7g14/ef5ffffd7bfffbf7ff7g14/eff7effff7ffffffbf7ffeeffff7ffffffffefffef3",
  "fffbf2ff6ffffffff7g11/7ff7g11/6efffffff3fff7f7fff7g29/dfffffdg17/7f7fff7g25/7ff7g12/7f",
  "ffff5fbffffdffffdg13/efffbg17/dg13/efffefbfffbfafffeg11/efffffffefffcg17/dfffff7g13/bf",
  "fffdeff76f3ff7g18/7fffffffefffedg18/7fff7feffffdg16/6dg16/5g12/dffff7f7ffffffff77g10/7",
  "7ffffff5g28/ddfffffdg15/7f5g11/7fff77g17/bg11/3ffffeefffffbffff7ffffffeffffff7fff66g16",
  "/eeg22/eg122/bfff9dg34/bg11/bg12/dbfffafffffeg23/ddg11/dffffcg25/effeg23/7ffffffff7g11",
  "/6ff6g20/6ff6g26/7ff7ffffffffbfffffbfffbf7ffffffff79g10/79ffff7df7ffff7g52/9g40/7g35/7",
  "g23/7g11/7g18/dg19/bfff3ffff7fffffe5g11/dg13/afff6g11/7ffffeeffff77g10/66ffffeg25/dg18",
  "/effeffffffffbfffffeg26/efdeffeg17/efdg29/dg41/dfffffffffeg11/efdfffefffffff7fffffffff",
  "efffffff7ffffff7fffdg13/eff76f7g15/5g10/7f5fffff52fff376ff74fffffff7fffcdefffcdeffffdg",
  "10/7fffff0g19/bfffffbff7bffff77g17/bf3ff7ffffff7fffffff3fff5g34/73g11/5fffff5g29/dg11/",
  "5g23/4g10/e4g23/7fffff4fffffbg55/eg11/eg23/effeg17/eg12/5g16/6effff77ffff7fffffe4fffff",
  "dfffffdfffff7fffffeffff77g11/5ffffeeg16/e6fffffff3g17/bffffdffff7f3fff3fffff5fffffdfff",
  "ff9fffffd57fff77g28/dg18/dffff17g129/7dfffffffbg23/7fff5fffffffbfffdf6g14/6dg10/efffff",
  "eg211/deg20/effefffffeg27/dg18/dg28/9f7ffff7g28/ddffffff7ffff7g22/3g22/7effff77g11/4ff",
  "fff9ffff7dfffff6fffff2fffff4g11/dg22/77fffff4f"]

/-- Packed bitset 46 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask46 : Nat := sunMask% [
  "fffffdg13/7g11/7g21/dfffffdfdfffdf3fffffffeg33/3fefff7fffffbg26/7f73ff7fffff9f75ff4fff",
  "ff7fffffbffffffffbff2ffeff6g11/dff7ff7fffff4ffffffffbfffff5ff5fffff7fffff5g14/bg33/7g1",
  "1/7feg14/5fffff77ffff5g24/5g33/edffffeffffffd7ffffddg13/effcg11/dg11/eg12/dffffdfb5fff",
  "f7fffbfffffff7ffffffff7fffff7ffffffbf75ffff7ff7ffffffbfffffef7fffbf3ff6ffffffff7ff7fff",
  "fffff7ff7g11/6eff5ffff77ff7ffdg11/7g19/75ffdfffffdffdg35/dfffff7f7ff7g18/5fbffffdbfffd",
  "g17/bg37/bfffbfaeffcg11/efffffffefffcg14/cffdfffff5g22/77f7ff7g14/7dff5fffffffecfffdg1",
  "8/7fff7ffff7fdg12/6dff7ffcg11/dff5dfffffff7ffffffff7f77fffffff77ffffffff7f777fffff5g28",
  "/dff7f755g12/77fffdg13/bffbg14/bffbg11/bffffeeg17/eg10/eeg16/eeg145/bbff9dg34/bg25/aff",
  "fafeaffeg19/efffddffffffafffadffffdf7ffff7g12/77g19/eg20/64fffff7fff76ef6g20/6ff6fffff",
  "fff65fffffcg22/7fffffbg15/9ffffffff5ffd5ffffd577g56/9g12/dg47/dfffffdg11/dg17/dfffffdg",
  "11/dfffffffbff7ffdffdg19/bfff3ffff6fffffe5fffffffbff79ffdff7ffbf7bfafff6g10/77ffff66ff",
  "ff75fffffffaff66ffdfe5g122/1fffffbg11/7fffffbfffff3g29/efffdfffffffbfef7fffffffffeffff",
  "feg15/7feg14/79ff9dg16/7f77g14/5f75ff55ffffbd6ffffd2fff276ffff5ffffff7fffcfffff45effff",
  "dffffff21ff2ff1fffff3g16/77ffffbff7fffff77g19/3ff7ffffff7fffffff3bff5g19/7ff7ffffffff3",
  "3f73ffffffff5ff7ffdff5ffffffff7g11/7fffffffedff5ffffffff5ffffffffdg13/e6g10/e4g20/7fe6",
  "ff0ff5ff3ffbg13/77g23/7g10/7fffffeefffff3feff6efeffffffff7fffeff6ffefeg18/efeg122/bdg3",
  "8/dffdffdfffffddffff9dg53/dffff9g127/b9f79dg27/ebg13/bfff9d6ffffdfffffffbfec5fffffffff",
  "eeffffeedg19/3g131/dfffdg31/dffdg14/dfffdeg20/efffeffdfeffffdg19/5ffdg14/7g29/dffdd7ff",
  "ff7ffffff7ff7fffffff7ffffff7fffdfffffff7ffff7g22/3ff9ffdg14/bf77ff7f77ffff77ff5ff4ff5f",
  "f5ffff7bff5ff6ff7f72ffbff4g11/dffff77g16/76fffff5f"]

/-- Packed bitset 47 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask47 : Nat := sunMask% [
  "20f4f8fffffffff5f912f6f822f6fa11f5f9f0fff80ff4ff50f6fcd5f4fdfcfffc00fff800f4ff22f6fbff",
  "f6fc8efef84ff4ffffffff23f6fa4af4f9aafcfa08fc0e0ffd0212fcf226fe7201fd1ef1fc9a44fc4f50fc",
  "0291fd1355ff7740fc2226fe2f00fc079ffe8a9bfd9b4fff46ffffff03fc06f0fc03a0f48193f5198ff504",
  "ffffffe2f662a3f73af0f498g13/1f401c4ff6480f4018cf40f80f4019ff7009bfd99cff44cffffff81fc0",
  "2ffffff31f5f188fcf80ff580ffffff22f62305f5f8f0f418fff40fffffff91f401ffffff04f400f0f40f0",
  "0f4011ff715ffffff7ff4f5ffffff01f61013f511a0f4f002f40f2ff50053f5f166f76619f51ff1ff9a01f",
  "40f50f4009ff52944ff6410f40000f48f40f401fff711eafeaa5ff444ffffffc5f44400f4f133f7ff31ff1",
  "f1ff7ff13f7ff3ff73f57f75ff1f75f99ff9f75f71fffffff55ff7f11ff1f11f71f55f7ff9fff9f9fff9f5",
  "ff75fffffff11ff1f11ff1faff4f88ff4088ffd8896f4faa6f62a85fd18f7f63afdfd9fdfff0895f409c4f",
  "f6c95f51f84f60f84f44d9ff608ffffffcff44cffffff85f408e4ff0970f4c0fffffffff76352f4f0fff66",
  "25ff5f8f8fcd85fffff50f442ffffff54ff6559f450ffffff72f6637fff40dafec8g12/51fc4050f4f1f9f",
  "d9911f5191ff51113f7f1f7f77733f73bf9f51951f51f51f51191fd15ffffff55f555ffffff19f5319fff9",
  "99bfd995ff555ffffff55f5d5ffffff2df4f001f4290ff52057f4f4a3fe2289fff8f1f43845f46f51ff209",
  "1f53fcdffec41f4f009f42f41f4211fff208bfca94ffff6ffffff01f42011f429f0f480f0f40ffff500fff",
  "ff4fafeaaf1f718f2f6fef2ff0ffffffff1f421f4fff4f4f444f6f66ff0f401fff682fafc88fff4f4fffff",
  "ff1f440ffffffa8fd88ffffff8ffff99afff8faffaa89fd98f8fdb8fffffffaffaafbffafddfffd88fd88a",
  "affafccfdfd9fff998afdcccffdccffffff8ffd8888fd8920f48288fc8a0ff52212f4f222ffa601f51af0f",
  "c1bffffff50f40291f42f44ff6691f51322f62f80f4031ff62f8afc8a4ff646ffffff01ff1f01ff0f33f7b",
  "319f5fb9ffd9b13f5f33ff7b3fffffff1f59b31f59ff1f79b91f59777fff7g12/11f7971ff7939bff9b7ff",
  "7f7ffffffd5ffd71ff793f3f7bb91ff999ff599b3f5f9fffffff1f5b9f1f59991f5bfd1ff9991f599fdfff",
  "df1f59d91f59fd5f5ddfffff9bbfd99dff5fdffffff95f59995ff99aaf6a288f488cff5449bfff1ffffffa",
  "9ff18fcf4dcd8f60fffffff99f405dcff64c8f40088f40faff6339ff601fafc8ceff667ffffff8ff40088f",
  "4f1f8fc88ffffffcffd889efcf8aafeaeaffd98ffffff88fc8ffafeaa99fca9ccffff88fc988afc8fdffc8",
  "99ffe88aafefacffccfffffff89fc98aafeab20fc8822fe2f1ffd113ffcf022fff201fd98fafc9882fc0ff",
  "ffffff1fc0146ff64ffffff01fc2f00fc091ffe008afc8fcffc44ffffff25fc0f0ffc0122f48008f4080ff",
  "501ffffff22f62a55f55ff8fd58f0f40ff0ff0091f42544ff6404f4000ff40f1ff4013ff6628afc89cff4f",
  "cffffff21fc0010f48171f59111fd993ff51113f5f133f733ddf55df1f5f911f51f51f51191f51155ff75f",
  "fffff17ff1f19f511ffffffbbfd99dffdddffffff33f7f311f51124f68f00f60a0ff70212f6fabafeaa05f",
  "7faf0f69f00f64fd0f602f9f60744ffe6ffffff0fff0f04f603fff6028aff8a4ff6c6ffffff25fe0200f60",
  "362ffaaffffff4ffd0f52fdfaffff6e41fd9af0fd1a51fd1f50fd0ad1fdfb44fffe40fd0b44fd4f40ff1b5",
  "fff0affffffefff6effffff41fd0a40fd1ba9fd8841f50ffff50053f5f467f76641f51cf1f51801f50f55f",
  "50899ff9f45ff6401f50037f73fffffff1ff700abffaag12/03f50001f50520f580ffffff2ff7f212fff82",
  "2f62309f5f8f0f45800f40f5ff40091f4014cff6f44f44600ff0f32f6231ff6108afc88g12/21f40802f40",
  "fbdfd9917f5191ff5f11ff5f137f73735f51df5f51915f51f55ff51bffd9955ff771ff51ff5f51f1ff7919",
  "fff99bfff995ff555ffffff15f5ffbdfd99f3f6a229f489fff5f4b3f4f06ff66f67f77ef3f6ba21f40ffff",
  "fffb9f40165fff465f444f1f44f21f401bffea8abfca8g12/21f40f31f40fb8fcf888fefa8ffdfabafffaa",
  "afefb89fdf8fcfcfc88fcfff8fcf8ddfffdddfffd88fcf88cfffff9fdf99ffef89afcf8cffefcffffff8df",
  "cfa88fff9ffffff0cf4180ff5001ef4f02ff6221df5f8fef43f1fffff5ef4019df6015cfff40df500fffff",
  "f2cff111ff600aeff886ffff6ffffff0ff4000df401f1f59191f5399ff711d7f5f533f737fffffffff73bf",
  "1ff1fd1f51191f515ffffff11f5f111f51ff3f5111fff119bfd995ff555ffffff3bf733ffffffb1fc80b0f",
  "428ffffffb2f4f0b2f66291f55ff0f418ffffffd0f410d9f401d4ff65b4f40890f40fd2f4019ffe989ffd9",
  "9g12/9ff400d4f445"]

/-- Packed bitset 48 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask48 : Nat := sunMask% [
  "20f4f8fffffffff5f812f4f822f6fa11f5f9f0fff80ff4ff50f4f8d5f4fdfcfffc00fff800f4ff22f6fbff",
  "f6f88afcf84ff4ffffffff23f6fa00f4f9a8fcfa00fc0a0ffd0212fcf222fe2201fd1af0fc1a44fc4f50fc",
  "0291fd1355ff7700fc0222fe2f00fc039ffe8a9bfd9b4fff46ffffff01fc02f0fc03a0f48091f5198ff500",
  "ffffffa2f622a3f73af0f418g13/1f401c4ff6480f40080f40f80f4019ff6009bfd99cff444ffffff81f40",
  "0ffffff31f5f188fcf80ff500ffffff22f62201f5f8f0f418fff40fffffff91f401ffffff00f400f0f40f0",
  "0f4011ff711ffffff4ff4f4ffffff01f40011f51120f4f000f40f0ff50013f5f166f66601f51ff0ff1800f",
  "40f50f4009ff40144ff6400f40000f40f00f401fff711aafeaa4ff444ffffff45f44400f4f133f7bf11f71",
  "f1ff7ff13f7ff3ff73f55f75ff1f71f99ff9f51f71fffffff55ff7f11f71f11f71f55f7ff9fff9f9bff9f5",
  "ff75fffffff11f71f11ff1faff4f88ff4088ffd8896f4f8a6f62a85f518f6f63afdfd9fdfff0895f409c4f",
  "f6c95f51f84f40f84f4099ff608ffffffcff44cffffff85f40884ff0970f4c0ffffff7ff76252f4f07ff66",
  "25ff5f8f8fcd85fffff50f440ffffff54ff6450f440ffffff72f6635fff40dafcc8g12/51f44050f4f1b9f",
  "d9911f5191ff51113f5f177f77733f73bf1f51911f51f51f51191f511ffffff55f555ffffff11f5119fff9",
  "99bfd995ff555ffffff55f555ffffff21f4f001f4280ff52057f4f423f62289fdf8f1f43845f46f51ff209",
  "1f53fcdffec01f4f001f42f01f4211fff208bfca84ffff4ffffff01f42001f421f0f480f0f40ffff500fff",
  "ff4fafeaaf1f518f2f6faf0ff0ffffffff1f401f4fff4f4f444f6f66ff0f401fff600fafc88fff4f4fffff",
  "ff1f400ffffffa8fd88ffffff8ffdf89afdf8faffaa89fd98f8fd98fffffffaffaabbffafddfffd88fd88a",
  "affafccfdfd9fff998afd88cffdccffffff8ffd8888fd8920f48288fc8a0ff50212f4f222ff2201f51af0f",
  "41affffff50f40291f40f44ff6611f51322f62f00f4031ff60f8afc8a4ff446ffffff01ff0f00ff0333f7b",
  "311f5fb9ffd9b13f5f33ff7b3fffffff1f59b11f59ff1f59391f59377fff7g12/11f5931ff7939bff9b7ff",
  "7f7ffffff55ffd71ff593b3f7bb91ff999ff59993f5f9fffffff1f599f1f59991f59fd1ff9991f599d5fff",
  "df1f59991f59fd5f5ddfffff99bfd99dff5ddffffff91f59991ff99aaf6a288f408cff5449bfff1ffffff8",
  "9ff18fcf45c88f40fffffff99f401ccff6488f40088f40faff6239ff600fafc88eff666ffffff8ff40088f",
  "4f1f8fc88ffffff8ffd889afcf8aafeaa8ffd98ffffff88fc8ffafeaa99fc89ccffff88fc8888fc8f8ffc8",
  "99ffe88aafefacffccfffffff89fc88aafeab20fc8022fe2f1ffd111ffcf022fef201fd18f8fc9800fc0ff",
  "ffffff1fc0144ff64ffffff00fc0f00fc011ffe008afc8f4ffc44ffffff01fc0f0ffc0120f48000f4080ff",
  "500ffffff22f62255f55ff0f418f0f40ff0ff0091f40144ff6400f4000ff40f0ff4013ff6228afc884ff4f",
  "4ffffff01f40000f40131f59111f5191ff51113f5f133f73355f55df1f5f911f51f51f51191f51155ff75f",
  "fffff11ff1f11f511ffffff9bfd99dffdddffffff33f7f311f51120f68f00f60a0ff70212f6f2aafeaa01f",
  "7faf0f61f00f60f50f602f1f60344ff66ffffff0fff0f00f603fff6028aff8a4ff646ffffff01f60200f60",
  "362ffaaffffff4ffd0f52fdfaffff6e41fd1af0fd1a51fd1f50fd0ad1fdfb44fffe40fd0a44fd4f40ff0b5",
  "fff0affffff6fff6effffff41fd0a40fd0ba9fd8801f50ffff50013f5f067f76601f518f1f51801f50f51f",
  "50099fd8f45ff6401f50033f73fffffff1ff700abffaag12/01f50001f50120f480ffffff2ff7f212fff02",
  "2f62201f5f8f0f41800f40f5ff40091f40144ff6f44f44400ff0f22f6231ff6008afc88g12/01f40000f40",
  "fbdfd9915f5191ff5f117f5f137f73315f519f5f51915f51f55ff119dfd9955ff751ff51ff5f51f1ff5119",
  "fff999ffd995ff555ffffff15f5ff9dfd99f3f6a221f408fff5f433f4f067f66f67f77ef3f63a21f40ffff",
  "fffb1f40165fff465f444f1f40f21f401bffe88abfc88g12/21f40f21f40fa8fcf888fcf88ffdf8bafefaa",
  "afefa89fdf8fcfcfc88fcffd8fcf8ddfffdddfffd88fcf888fffff9fdf99ffef88afcf8cffcfcffffff89f",
  "cf888fff9ffffff0cf4080ff5001ef4f02ef6220df5f8fcf41f1dffff5cf4009df4014cfff40cf400fffff",
  "f0cff011ff6008eff886ffff6ffffff0df4000cf401f1f59111f5191ff51157f5f533f733fffffffff73bf",
  "1ff1f51f51191f511ffffff11f5f111f51ff1f5111ff7119bfd995ff555ffffff33f733ffffffb0f48090f",
  "408ffffff92f4f0b2f62291f51ff0f418ffffffd0f40091f401d4ff6490f40090f40f90f4019ffe889bfd9",
  "9g12/9ff400d4f445"]

/-- Packed bitset 49 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask49 : Nat := sunMask% [
  "31fdf9g12/33f7ff3bf7fb33f7fbf1fff82fffff79f6fcfff4fdfdfffc23fffe6df4g17/effeg11/a3f6ff",
  "fbfff9fbfdfbg13/bfdfbffff72fbffffffff9ef5fc4ffafe3ffffd93fffffff3fe26fefe6g11/dffffddf",
  "ffff46fffffffbfffff0fd13fdffdffffd5g14/bfe62f3ff7af0fddbg15/cc3f7fff7f7fff7fcfcg12/5ff",
  "ffdfffffc4g10/ce2ffffff7ffdf5fffdfdg15/7676ff7fffff55dfffc4g10/6cdffffff6ff677ffff4fff",
  "ffff7fff5dffffff7g11/6ff67dfffd5db5fdff77f5dfffffff7ff7ff7ff7fffff7bff7ffbf35fc8f7ff4f",
  "ffffdaf66ffef37ffbf2cf4g11/7ffffffff7ff5dfffffffe5f4eff4fdff33ffff77ff5ffffffff3g17/3f",
  "75fbbffff7ff71fffffff7fff7f73ff3f3bf75g11/dfffffdf7ff75fffffff33ff3ffbff1fbffdf9ffffdg",
  "17/baafffbag24/efffecbfffbfacffcg11/efffffffeffdcfffffffbfffeefcff89fdffd7g15/dfdfff77",
  "e7ff7fefcfddcffffff7ff55fffffff7cff75g18/7fff7efefffdg12/7dfd74fcfdf5fffffff5ff5dfffff",
  "ff7fff5ffff7777f77ffdf75d75fd5ffff575fffdf5g28/ddfffdddg12/77fff5g11/bg19/bfeaefffffff",
  "bfffefffeeffbffbaffffbfffffeefffffeg17/efffeeffffffefffffffbfeaafffefff1fdd1ffff5g12/5",
  "fffffff3f77bf3fffff7ff5g10/5f1f5fff5f7f777fff7g11/7dffffdddfffdfdfffffff9fdf9ffffffb9f",
  "f99g12/bbfff9fffffffbffbbf8fdbbfffffffaffaaffffaffffffdabffafeaffeg13/eefdccfffdccffff",
  "ffaffdadf9fd8b39fdd3g12/33fffb7bffe7fffffff1fd5bffffff7af6f2bffcffe4ff66b3ff772af66g14",
  "/efecf6ff64fffffff21ff7ffdff5f77fff7g12/33f7fb3fffbffffffff1f59b35fd9ff9f79bfff5d777ff",
  "f7g18/7ff7g21/5fff7ffff9bfffffff5fffdffffffb3f5f9g13/1f599b3ffbffbffbffffd99fffffdfff7",
  "ffbbf7g17/dfdfff5fdfffffff7f5fdffffffbbfffffdg10/bbg10/abff3ffcf5dff9fe1fffffffbff48ff",
  "dff7ffbf72fafff4g10/75ffefccffff77fffffffaff42ff8fcg23/df9fbffeffffffafffffff9fcg11/ce",
  "ffeg11/bfddg10/eccfefefefffddffffffffdfcfcfaffeff1fdfff7g13/df1fbfff2f3fffafafdf8fffdg",
  "11/cf1f6fffcfffffff9fcg11/efcfffcfffffff4fffffff7fefffffcf577fddf7dffddg12/3ff66a77f77",
  "ffffffff3ff0fffffffbff6a765ff652ff6266ff46fffffff7ff6eeeffccdeffcfcffffff21fc28f1fef1f",
  "3fdf1fffdddffffff33f7f13ff733fff77ffffff9bbfd9ffbfd9dbff59f7fff75ffffff3fff5g22/dddfff",
  "fff33f7fffbff99f5ffdff5ff5ffffffff3g11/7fffff0ffdff5fffffffe0ffffebff6ffeg11/4g10/e4g2",
  "0/7fe2ff0fe0ff3ffbg13/77g10/63ffbbf2fffa73ffbffeffaafffffb66fffef3ffff6effeg11/eefffff",
  "fefffeeg13/2ffbbg120/31fdg14/bbfff97ff7376ff7faf0ff5821ff5ffffd98ffff91fffffff7f7762af",
  "f5g11/deg18/6ff57cf2fd1fbdfd9f77ff5fffffff7ff7ffffffff37f73ffdfd9f35fd1f7fff7fbfffbfff",
  "ffff3ff73g17/dfffffdf7ff55ffffffff7f5fffdfddffffffffdf7fdffffffbffff9g13/bffba7ffc4fff",
  "ffffbffd996ffff4fffffff9fccg10/eedeffcfdg12/31f5fff3ff0ffffdfffdg10/bbffffbbfeffabffff",
  "fdfdffabfcfff8fcg14/abfefffdg13/eg20/bdfcfff8g11/dfdfdfffffffffdfdg11/efefdfffffffffef",
  "fcdffffeffdfffdefffeeg15/eeceeffcceffffeg13/dfcfdf5fdd7g13/7f5f57bffbg11/bbfffffff9fd9",
  "9fff5f5ffffff73f7f77ff7ffffffff7g11/7ffff7g22/9ff5f57g10/5fffbf76ff7f77ff0f51ffffffff8",
  "fd1ffff58ff4ff6ff7f72ff8ff4g11/dffffdg17/56ff4fd4f"]

/-- Packed bitset 50 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask50 : Nat := sunMask% [
  "31fdf9g12/33f7ff3bf7fb33f7fbf1fff82fffff79f6fcfff4fdfdfffc23fffe6df4g17/eff6g11/23f6ff",
  "fbfff9fbfdfbg13/bfdfbffff72fbffffffff9ef5fc4ffafe3ffffd93fffffff3fe26fefe6g11/dffffddf",
  "ffff46fffffffbfffff0fd13f1ffdffffd5g14/bfe62f3ff7af0fddbg15/cc3f7fff7f7fff7fcfcg12/5ff",
  "ffdfffffc4g10/c62ffffff7ffdf5fffdfdg12/7ff7676ff7fffff55dfffc4g10/6c5ffffff6ff677ffff4",
  "fffffff7ff75dffffff7g11/6ff675fffd55b5fdff77f5dfffffff7ff7ff7ff7fffff7bff7ffbf35fc8f7f",
  "f4fffffdaf66ffef37ffbf2cf4g11/7ffffffff7ff5dfffffffe5f4eff4fdff33ffff77ff5ffffffff3g17",
  "/3f75fbbffff7ff71fffffff77ff7f33ff3f3bf75g11/dfffffdf7ff75fffffff33ff3ff3ff1fbffdf9fff",
  "fdg13/bfffbaafffbag24/efffecbfffbfacffcg11/efffffffeffdcfffffffbfffeefcff897dffd7g15/d",
  "fdfff7767ff7fefcfddcffffff7ff55fffffff7cff75g18/7fff7efefffdg12/7dfd74fcfdf5fffffff5ff",
  "5dfffffff7fff5fff77777f77ffdf75d75fd5f7ff575fffdf5g28/ddfffdddg12/77fff5g11/bg19/bfeae",
  "fffffffbfffefffeeffbffbaffffbfffffeefffffeg17/efffeeffffffefffffffbfeaafffefff1fdd1fff",
  "f5g12/5fffffff3f77bf3fffff7ff5g10/5f1f5fff5f7f777fff77g10/7dffffdddfff5f5fffffff9fdf9f",
  "fffffb9ff99g12/bbfff9fffffffbffbbf8fdbbfffffffaffaaffffaffffffdabffafaaffeg13/eefdccff",
  "fdccffffffaffdadf9fd8b31fdd3g12/33fff33bffe7fffffff1fd5bffffff7af6f2bffcff64ff66b3ff77",
  "2af66g14/efecf6ff64fffffff21ff7ff5ff5f77fff7g12/33f7f33ff7bffffffff1f59b31fd9ff9f79bff",
  "f5d777fff7g18/7ff7g21/5fff7ffff9bfffffff5fffdffffffb3f5f9g13/1f599b3ffbffbffbfbffd99ff",
  "fffdf7f7ffbbf7g17/dfdfff5fdfffffff7f5fdffffffbbfffffdg10/bbg10/abff3ffcf5dff9fe1ffffff",
  "fbff48ffdff7ffbf72fafff4g10/75ffefccffff77fffffffaff42ff8fcg23/df9fbffeffffffafffffff9",
  "fcg11/ceffeg11/bfddg10/eccfefefefffddffffffffdfcfcfaffeff1fdfff7g13/df1fbfff2f3fffafaf",
  "df8fffdg11/cf1f6fff4fffffff9fcg11/efcfffcfffffff4fffffff7fefffffcf577fddf7dff5dg12/3ff",
  "66a77f77ffffffff3ff0fffffffbff6a765ff652ff6262ff46fffffff7ff66eeffccdeffcfcffffff21fc2",
  "0f1fef173fdf1fffdddffffff33f7f13ff733fff77ffffff9bbfd9ffbfd9dbff59f7fff75ffffff3fff5g2",
  "2/dddffffff33f7fffbff99f5ffdff5ff5ffffffff3g11/7fffff0ffdff5fffffffe0ffffebff6ffeg11/4",
  "g10/e4g20/7fe2ff0fe0f73ffbg13/77g10/63ffbbf2fffa73ffbffaffaafffffb66fffef3ffff6effefff",
  "ffff7fffeeffffffefffeeg13/2ffbbg120/31fdg14/bbfff93ff7372bf7faf0f75821ff5ffffd98ffff91",
  "fffffff7f7762aff5g11/deg18/6ff57cf2fd1fbdfd9f77ff5fffffff7ff7ffffffff37f73ffdfd9f35fd1",
  "f7fff7fbfffbfffffff3ff73g17/dfffffdf7ff55ffffffff7f5fffdfddfffffff7df7fdffffffbbfff9g1",
  "3/bffba77fc4fffffffbffd996ffff4fffffff9f44g10/eedeffcfdg12/31f5fff3ff0ffffdfffdg10/bbf",
  "fffbbfeffabfffffdfdffabfcfff8fcg14/abfefffdg13/eg20/bdfcfff8g11/dfdfdfffffffffdfdg11/e",
  "fefdfffffffffeffcdffffeffdfffdefffeeg15/eeceeffcceffffeg13/dfcfdf5fdd7g13/7f5f57bffbg1",
  "1/bbfffffff9fd99fff5f5ffffff73f7f77ff7ffffffff7g11/7ffff7g22/9ff5f57ffffffff7f5fffbf76",
  "ff3f77ff0f51ffffffff8f51ffff58ff4ff6ff7f72ff8ff4g11/dffffdg17/56ff4fd4f"]

/-- Packed bitset 51 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask51 : Nat := sunMask% [
  "7g17/73fffffbffff73fffff7g10/7g12/dffff73g41/3fffffbfffffbg29/bffffffff9fffff4g11/bfff",
  "fffffbff2fffffeg11/dg11/4ffffffffbg20/5g14/bg11/affdg20/7g11/eg14/5g11/5g65/dg11/dg17/",
  "cg11/dg29/dfb5ffff7g11/7g18/7ffbf75ffef7fffffffffbfffffef3fffbfbeg22/7g15/eff5ffff33ff",
  "ff7fff5ffffffff3g17/3ff5fffffff7g15/7ffbffbg17/dfffffff7fff5g14/bff1fbg29/bfffbg29/efb",
  "fffbfaeffeg11/efffffffefffeg14/effffffffdg32/effdfffffff7g12/cg22/7fff7ffeg16/7dfffffc",
  "g11/dg11/7g10/77ffffffff7g47/dfffffdg13/77g56/eg17/eg29/eg145/b9ff9g13/bbg17/bffbg25/a",
  "fffafeaffeg23/cfffffffafffaffdff8f7g17/77g41/5fffff7g40/75fffffdg244/bbfffffdg10/bbg10",
  "/bfff3fffffdffdff5fffffffbfff9ffdff7ffbff3fafffeg11/7fffffcfffff7fffffffafff6ff9g125/1",
  "g23/bfffff3fffffag23/eg11/bg35/7g10/77ffff7dffdg19/77ff7g11/4g11/bf6dffff2fff2feg11/7f",
  "ffefefffcfeg11/21ff2ff1fffff3g16/33ffffbfffffffff7g29/7g43/33g11/5fffffdff5ffffffff3g1",
  "1/7fffff2ffdff5g14/bg17/eg11/4g20/7ff2ff0ff1ff3ffbg14/7g11/3ffbffffffff7g23/3fffffeg22",
  "/efffeg14/eg124/bdg16/bg11/efffffffffdffdffdg11/9g13/ag35/effffffeff9g128/dg10/bg18/bf",
  "fbf7fff4fffffffbfff9f6g12/bffcg11/eg26/3ff9g19/bbfffffbg16/effffffdg16/bbg47/8g11/dg53",
  "/dffffeg23/eeffdfeg24/5ffdg14/7g29/dg16/7bg16/7g11/7g27/bffdg17/bfffff7ff7ff6ff7ffffff",
  "ffdffffffffbff4ff6ff7ff2ffaffcg11/dg23/6ff4ff4f"]

/-- Packed bitset 52 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask52 : Nat := sunMask% [
  "7ffffdg19/bffff7bfffffdg10/7g10/dfdfffc7bfffe7dfdg33/bfffffbfffffbg26/7ffbffffffffdffd",
  "ff5fffff3fffffbffffffffbff2ffeff6g11/dg11/5ffffffffbfffffdff5g11/5g14/bffeg29/dffffff7",
  "fffff7g16/5g11/4g12/6g34/ef7ffffffffddffffcdg11/ddffffff6ffef7ffffcfffffff7fffddffffff",
  "7g16/dfffddfbfffff7ff7g23/7ffffffff7ffcef7ff5ffffffbfefffef3fffbf2ff4g20/7ff7g11/5ffff",
  "ffff3bffff7fff5ffffffffbg20/dg11/9g11/7f7bff3g17/dfffffdf7ff7g15/bff1fbfffffffffdg17/b",
  "g31/efffedbfffbfaeffeg11/efffffffeffdcg14/cffdg22/dfffff77f7ff7g14/7ffd7g12/dg18/7fff7",
  "efffffdg15/dfcfffdfffffffffdffddg11/dffffff7ff7fffdf7df7ffffffff5fffffff5g28/ddfffdfdg",
  "17/5g34/bg17/efffffbfffffbfffffeefffffeg17/efffeeffffffeg15/eg122/b9ff9dg12/bbg17/dg11",
  "/bffbg12/dabffbfeag26/dcg11/dfdffdf3dffd7g12/bfffffffffeffffffffdfdffffffff7ff7fffffff",
  "ffcfff6bffff72ef66g14/efecf6ff6cg14/dff5f7ffff7g12/bbffffbfffbffffffffdf5dg10/79ffff7d",
  "f7ffff7g52/dg38/df7g29/7fffbf7g23/7g11/7g15/dg10/bbg10/bfff3ffcf5fffdfe5g10/79ffdff7ff",
  "bf7ffafff6g14/efccffff77g10/5fffcfcg23/dfdg19/dfdg15/eg11/bfdg11/ecdfefefffffdg21/9g19",
  "/dfdfbfffffbfffffefffffffdg15/efffcfffffff9fcg11/efcfffcfffffff6g15/ef7ffffdfffffddg16",
  "/eg17/cg11/bffdfffdafffaeefffeg11/eeeffdcdeffdfcfffffff9fffff9fffffbg16/bfffffbff7bfff",
  "f77g10/ddffbfd9ffff7fffffff7ffffff3fff5g32/bf7fffffffffdffdffdff5ffffffffbg17/cffdffdf",
  "fffffff1fffffbg17/4g10/e4g26/cff4ffbffbg37/7g17/eefffefbffff6eg22/effffeg13/eg124/39g1",
  "6/bbfffdffff3ffffffffdff5f7dffdffffdbfffff95g51/5fdfafd1g128/df7fdffffffbg23/7ffd4g11/",
  "dd6ffffcfffffff9fdcg11/efeffdfdg22/cg19/bbfffffbfefffffffffdffffeffefff9fdg14/abfefffd",
  "g13/eg21/dfdfff8g13/dfdg11/dg41/deffffeg15/efcefffffeffffeg15/dfffdffdg16/dfdffffbg20/",
  "dff9ffffff5ffffff7ff7ff7g23/7ffff7g22/bg20/bf76ffff7fffcfd7ffffffff9fdbffff7bffcff6fff",
  "f72ff8ff6g16/dg17/5fffcfd6f"]

/-- Packed bitset 53 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask53 : Nat := sunMask% [
  "g37/dffffeg14/efdfdfffceffffefdfcg17/effeg52/eg15/efffffeg17/efefffeg25/eg15/dfffdg27/",
  "efffffff7g23/7g67/dfdg15/7ff7ffffffff5g17/7fdffffffeffeg14/7g11/7g11/7ffffdfffdfffffff",
  "f7g26/7ffffffff7ffeff7ff4ffffffff6g11/7ff4g20/7ff7g17/dff7g38/7ffffffff7ff7g44/7ff7g49",
  "/eg43/eg41/cg31/7fefffffffffdffffffff7ff5g13/dg18/7g32/dfffffffff5fffdg11/dfffff777f7f",
  "ffff7g11/5fffffff7g48/77fffdg33/eg65/eg23/eg123/dg21/dg13/dg11/eg15/deffffffeg17/efffc",
  "fffffcg11/dfdffff7dg22/7g12/dfdffffffff7g47/7g11/77fffffdg145/dg17/5g35/7g17/dfffff5g2",
  "7/dg29/cfdfffdfeg11/efffdg29/efcg21/cfcg23/dfdg19/dg13/eg17/dg11/efffefefffffdg21/5g19",
  "/dfdfffff6fffffffefdg19/5f6fffcfffffffdfcg17/cfffffff4fffffff7fffffffefffffffffdfffdg4",
  "9/dffffeffefffffeg11/effeffcfdeffdfcfffffffdfffffdfefff7fffffffffdg11/d7ff7f7g21/dffff",
  "f7ff7ffff7ffffff7g35/77g11/5fffff5g23/7fffffcfffff5fffffffefffffffff6g25/eg27/cg34/77f",
  "ffff6g34/7eg22/effffeg13/eg124/7dg21/d7ffff7fffffff4ffff75fffffffdfffffff5g11/eg41/dfe",
  "fdfffdffff77g22/77f7fffdfdff75ffff7g47/7ff5fffffffff7fffffdfdfffffffffdf7fdg11/dg18/7g",
  "16/deffff4fffffffdfdg14/effdg14/75g37/eg21/cfdg14/effefffdg13/eg27/eg15/dfffffffffdfdg",
  "41/deffffeg18/eg26/dfff5g19/dfdg33/7fdg36/7g30/7g19/7fff7f7fff4fdfffffffffcfdfffff7fff",
  "4g11/cg19/dg26/"]

/-- Packed bitset 54 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask54 : Nat := sunMask% [
  "7g23/7fffff77fffff5g10/7g12/dg98/dfffff5g11/dg29/dfffffdfffff5g20/dffdfffff5g20/7ff7ff",
  "4ffdg20/7g26/5g11/5g49/7fffffffffdfffff5g29/dfffffff7fff5fffffff7g11/7fffffffff5ffffff",
  "f7g11/7g29/7g11/7g35/7g24/7ffff7fff5ffffffff7g17/7ff5g19/7fff7g11/dg11/dfffffdf7fff5g9",
  "2/eg22/eg18/efffffdg35/cffdfffffff7g12/cff7g23/7g20/dfffffcg34/77fffffdff7g47/dg19/77g",
  "131/dffdfffff5g20/7ff7g11/5g14/5g26/dfffffdg26/dffdg32/dg53/effdfffffdg14/dffdf7fffdg1",
  "3/77ffff7g12/dffdfffffff7g12/5ff7g35/5fffffff77fffffdff5g161/dg86/dg29/cffdffdg14/dg17",
  "/dg11/dffeg23/cg47/dg44/dffeg23/efffff5g29/7fffffeg23/eg11/dg35/7g14/dffdffdg35/dg13/e",
  "dg28/efffdfeg18/dg22/7fffff7g35/7g39/dfffffff77ffffffffdff5fffffdff5ffffffff7g11/7ffff",
  "fcffdff5g17/7g26/dg20/7fffff4ff5ff7g17/7g10/77g41/eg22/eg18/eg124/75g22/7g12/4ff5ffdff",
  "5g11/dg17/dg11/dg19/7ffffff6ff5g128/dg38/5g11/dfeg12/dffdg13/eg24/7ff5g50/dg23/dg41/eg",
  "94/efffdg26/5ffdg14/7g64/7g11/7g27/dg26/7fffff4g11/dffffffffdff4g11/cffdg11/dg26/4ffdf"]

/-- Packed bitset 55 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask55 : Nat := sunMask% [
  "35fffdg18/33f7ff73fffff1ffff2ff6ff7ff7fffffffffdffffe9fffc39ffff33g13/effeffeffffffff2",
  "bfeff6bffffbg23/67fefe33fffff1fcff74fcff7cfcg14/e9fefe2efeffffffffbffffffbffffeffffeff",
  "ffff3bfffff9fdfff5g23/3fffefbfffff3g23/7g17/1g29/9fffeg35/73ffffff6g21/7g11/efeffff3bf",
  "ff77ffff7ffffff7ffff7ffffff3bfff63bfff7bfffff7ff7g14/effffffff7ffffffff3ff4ff7ff4fffff",
  "fff6fffffbfffff2ff4ff7ffdffffffffefffff7ff7ffffffffeff4ffffffff37g16/bbg10/7ffffff9fff",
  "fb9ffff7df7fffffffff5ffffb9fffff9g22/7ff7ffffffff3bffffb9ffffbg23/effefeg13/dg16/effff",
  "fbdfdffacfeffbfffffbffefcffffffeffcg14/eeg25/dfffff7f67ff7fffffdff7fffff7ffdg19/cfffff",
  "f7ffff77ffff6fffffcg12/7ffdf47ffdf7fffffff5f5fdg11/df7fff777f7fffdf7fffffffffdf5ffffff",
  "f7g18/7ffdf5fffffdfffdfd7ff7f7ffffff7ff5f5g11/5fff5fdfffffffffdfffffefeg27/7g11/dfcfff",
  "4fffffdf5fffffcfffcfdfffffefffffffffcfcg126/bdfffdg12/bbfffdg13/8g11/ag16/b9fffcbag17/",
  "efffcfffffcffffffbffffcf8ffff3dfffffdfdffffffffbfffff27fffefffffff4fcg26/bdffff2ef6ffb",
  "ffdff3ffeffffffff6ff6ffffffff2ffffffdffff37fff77ff5ffffffffbbfdff3g12/5f5fffff7fffff7f",
  "ffff7ff77g16/75fff73ffff7fffffffff7f7fffffffdfff7fffffff7g17/bfdg15/1f5ffb3f7g23/dfffd",
  "f5fff7g19/5ffffffffbdfdg15/dg11/bg10/bffffffcfcfff8feg15/cfffffbfdffbffcffbg12/afcg14/",
  "bffcfffcfcfffdfffdg12/bffffdfbg16/b9fdfffbg11/dfffff9fdfdfbfdfffffdffbffffdfbfffffffdf",
  "fffffffb9fdfffffffff5fffdg17/dfbfff6f3fffffefeg21/6g13/efff5fffdfffefffefefffffff4ffff",
  "fffffefffffef7fffffffdg16/effffefffffff8fdfff8fffff8g11/cffffadfdfeefffffbfffffbffffee",
  "ffdffeffdfeffffffb9ffffb8ffff7ffffffdfffdffffffbffffd3ff7f7fffffffff5ff75f5fff9fdfffff",
  "7f7f5g10/3fffff3ffdg26/3bf7f7fffffff5fffff5f7fffffffffbg11/7f7fffff6fff4f6fffbf6fffff7",
  "fff6g25/efffeg17/dfefff8g25/dfffffffffbfffff8fdfff9fdg14/ecfffffbfdffeefdfff9g16/effff",
  "efffffffbfdg13/dg21/7f6fff7g11/5fffffdg23/7g13/5fffffeg15/7f6fffdf735g17/bfffd63fff7ff",
  "fffff0ffff35f5fffff4fffffff76fffffedfcfefffffff7fff7fffffffbfcfeg12/bffdfdfafcffbdfffd",
  "77f7g13/d37f7f737f7fff7f5ff35f5ff7g17/bffdfffff5ffbfffffbffffdffffff7ff5ffffffff3ff5ff",
  "bdfdfffffffffdg10/bbg10/77fffffbffff67g16/6g12/9ffff33ffffbg23/7dg15/dg12/bbffffabfeff",
  "bbfffffdffffa8fefff8fdg14/adfcfffcfffff9ffffbffefcfbfffdg12/bdfcfea8g10/7ffdfdffffffff",
  "fdfdffffff7g17/7ffdfffffff77fffffeffdfeg11/5fffefceg23/6ffdf7f5fffffff5fdfffffffffdfd7",
  "7fff7g19/dfffffffff7fffffffdfffd7dfffffffdf5g12/7ff5f5g19/7g17/bfdfff3f6fff3f7fff0fcff",
  "fffffff8fdfffff7fff4fffffffefff8fffff3fffffffeg23/4ffffffff"]

/-- Packed bitset 56 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask56 : Nat := sunMask% [
  "7ffffdg18/7bffff7g11/efffff7g17/ebfffc7bg22/eg12/bg10/bg29/3bg16/7g18/bffffbeg17/bg17/",
  "bfffffbg29/bg83/bfffeg36/7ffffffeg35/eg10/7g11/7g16/7fffff7bfffff7ff7g14/effffffff7fff",
  "fffffbffcff7ff5ffffffff6fffffbfffff2ff4g20/7ff7g11/4ffffffff3g29/7g11/bg53/7ff7g20/bg2",
  "3/eg35/efffffbffdffaeg22/effdg15/eg25/dfffff7ff7ff7g14/7ffdg19/cg12/7ffffefffffcg15/df",
  "4fffdf7fffffffff5fdg11/dffffff7ff7fffff7g11/5fffffff7g29/dg21/5f5g11/5fff5fdfffffffffd",
  "g35/7g11/dfdfff4g13/cfffcfdfffffefffffffffcfcg126/bffffdg31/eg28/bffffcfag27/cg11/dfbg",
  "22/bfffffag12/efcg26/bfffff2ef6g20/6ff6g20/7ffff77ff5ffffffffbbffff3g14/5g11/7fffff7ff",
  "7g78/bg19/7ffbg32/7g23/7g39/bg10/bffffffefcfffbfeg15/efffffbfdffbffcg15/afcg17/cfffefc",
  "g25/dg19/bfdg21/bfdfffbfdg13/dfbfffffffdg25/dg17/dfbfffffbfffffefeg21/eg13/eg11/efffff",
  "efffffff6fffffffffefffffef7g24/eg14/dfffbg22/affdfeeg16/eeffdffeffdfefffffffbfffffbg22",
  "/bffffd3ff7g23/dfffff7g14/3g36/bf7g17/7fffffffffbg13/7fffff6g17/7fffeg25/eg27/eg41/eff",
  "fffbg16/eefffffbffffeeg22/effffeg23/dg21/7fffff7g11/dfffffdg23/7g19/eg15/7fefffdff3g18",
  "/bfffd6g12/efffffffdfffffdfffffff76g30/bfcg17/dfdfafcffbfffff7g17/3ff7g11/5ffbffdg20/b",
  "ffdg26/7ff5g11/5g26/bbg40/6g12/bg51/dg12/bbfffffbfeg14/bbfefffbfdg14/affcg17/efcfbfffd",
  "g15/cfefag10/7ffdfdfffffffffdfdg24/7g10/77fffffeffffeg15/efceg26/dg23/dfd7g34/7g11/dg2",
  "4/7ffff7g43/bf7fffbf7fffeg11/bfdfffff7fffeg11/ag37/5ffffffff"]

/-- Packed bitset 57 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask57 : Nat := sunMask% [
  "3g23/7bffff7g11/bfffff7g23/3bffffbbg16/eg12/bfffffbffffbg29/3bg11/effff7g18/bffffbeg10",
  "/bffffffbffffeg12/bg89/bg29/bfffeg36/3g28/7g18/3g17/7ffff7fffffffbfff6fbg10/7ff7g23/7f",
  "fffffffbffcff7ff5ffffffff6fffffbfffff2ff4ff7ffdffffffffefffff7ff7g11/5ffffffff3g17/bg2",
  "3/bbg23/bfffffbg35/bfffffbffffbg26/eg32/efffffbffdffaeffffbfffffbffefcffffffeffcg41/df",
  "ffff7ff7ff7g14/7g22/cg12/7ffff6fffffcg15/df4fffdf7fffffffff5fdg39/7g37/dffffff7ff7f7ff",
  "fffffff5f5g15/5fdfffffffffdg35/7g11/dfdfff4fffffdf5fffffcfffcfdg15/cfcg126/bg65/bffffc",
  "fag27/cg11/cfag22/bfffffbg41/bfffff2ef6fffffdff3g11/6ff6g26/7ff5ffffffffbbfdff3g26/7ff",
  "fff7g26/bg14/7f7g11/7g25/bg55/7g23/7g39/bg10/bg12/bfeg15/efffffbfdffbffdffbg12/afcg17/",
  "cfffefcg20/bffffdg18/bbfdg21/bfdfdfbfdfffffdffbffffffbfffffffdfffffffffbfdg33/bfffffbg",
  "29/eg13/efffffffdfffefffffefffffff6fffffffffefffffeg45/ag17/effffbffdfeefffffbfffffbff",
  "ffeffffffeffdfefffffffbfffffbffff7g10/dffffffbfffff3ff7g23/dfffff7g14/3fffff3ffdg27/bf",
  "7g17/7fffffffffbg13/7fffffffffefeg11/7fffeg25/efffeg23/ag25/dg23/dg14/eefffffbfdffeefd",
  "fffbg16/effffefffffffbg105/eg17/7fffff7bg22/dfbg16/bffdfffff5fffffff7eg22/7fffffffbfeg",
  "17/dfdfafcffbfffff7ff7g13/d3ff7g17/dg32/bg10/dffffff7ff5g11/5g26/bbg40/6g12/bffff7ffff",
  "fbg161/7ffdfdfffffffffdfdg27/dfffffff77g10/eg11/5fffefcg27/dg23/dfd7g34/7g23/5g55/bfff",
  "ffbf6fffbf7g15/bfdfffff7fffefffffffefffafffffbfffffffeg23/dffffffff"]

/-- Packed bitset 58 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask58 : Nat := sunMask% [
  "g25/bfffffbg10/bg53/eg12/bfffffbg33/efffffffffefffffeg23/efffffeg25/eg43/3fffefbfffff7",
  "g71/bg39/73ffffff6g21/7g11/eg24/7ffff7fffffffbfff7fbg10/7ff7g23/7ffffffffbffeff7ff7fff",
  "fffff6g11/2ff6g20/7ff7g11/7ffffffff7g41/bg104/efeg30/eg11/aefeffffffffbffeg59/7f6g18/7",
  "g22/eg12/7ffff6fffffeg31/7f7g15/7fff7fffffffff7g11/7g59/7f7g15/7g17/efeg27/7g31/efffeg",
  "183/eg33/ebag17/efffeg19/bg28/bffffefffffff6feg32/2ef6ffffffff3ffeffffffff6ff6g20/7fff",
  "ff7ff7g14/3g12/7f7g17/7g26/3ffff7fffffffff7f7g57/7g35/7g23/7g50/bffffffefffffbfeg15/ef",
  "ffffbffffbg18/afeg68/bbfffffbg17/bg23/bg17/bg35/bfff6fffffffeg23/6g39/6g47/eg13/bg28/e",
  "g11/bffffeffffffeffffefffffffbfffffbg28/7ff7f7fffffffff7g17/7f7g12/3g36/bf7f7g13/7g25/",
  "7g11/eg11/7fff6g25/eg69/efffffbg16/eefffffbffffeeg75/7g83/7g48/bffffffff7fffffff7eg32/",
  "efeg30/77g16/3ff7fffffffff7f7ffffffff7g26/7g20/7ff7g11/7g68/eg12/bg10/bg59/bbfeffbbg10",
  "/bbfffffbg19/eg14/bffffffbg34/7g41/7g10/7g29/eg39/7g135/bf6fff3f7fff6fefffffffffbfffff",
  "ff7fff6g11/ag46/"]

/-- Packed bitset 59 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask59 : Nat := sunMask% [
  "g37/dffffeg18/dffffeffffffdg22/eg17/eg34/efffffffffefffffefffffeg17/efefffeg25/eg15/dg",
  "27/7fffefffffff7g23/7g47/dg39/77g40/eg12/7g11/7g11/7fffff7g11/7ff7g23/7ffffffff7ff6ff7",
  "ff4ffffffff6g11/6ff4g20/7ff7g11/5ffffffff7g47/7g47/7ff7ffffffff7g35/effffeg30/eg12/eg7",
  "3/7f6fffffffffdffffffff7g22/cg12/7ffffefffffcg15/dfdg13/5f5fdg13/7fff777f7fffff7g11/5f",
  "ffffff7g48/7ffff5g15/5g17/eg29/7g11/dg23/cg17/dg129/dg35/dg11/eg17/dfffcfeg17/efffcg17",
  "/dfdffff7dg22/67fffefffffff5fcg32/6ef6g20/6ff6ffffffff7ffffffdg161/5f5fff7f7g29/7g23/7",
  "g11/dg15/dg29/cfcfffdfeg15/dfffffffdfffffcg15/efcg17/dfffcfcfffdg65/dfdg29/dg21/5g27/6",
  "fffffffeg23/6g39/4g25/dg16/effffefffffffdfdg21/dffffeffdfeeg16/effffffeffffefffffffdff",
  "fffdg15/dg12/7ff7f7g21/dfffff7g14/7g35/7ff7f7fffffff5fffff5g23/7f7fffffffff5f6fffff6ff",
  "fff7fff6g25/eg27/cg41/eg22/eeg10/eeg73/7g17/7fffffdg23/7g35/7ffffffff7g23/6ffff7g12/7f",
  "fffffff4fffffff7ffffffeffcfeg21/eg17/dfdfffcffffffff77g31/5ff75f7ff7g20/dg26/7ff5fffff",
  "fff7ff5fffdfdfffffffffdg52/eg12/dg34/7dg34/effefffffffffdg11/cfdg14/edfcfffdg13/eg21/d",
  "fdffeeg10/7ffdfdg18/7g17/7g10/7g29/eeg23/6ffdfff5g65/dfffdg73/7f7fff7f7fff4fdfffffffff",
  "cfdfffff7fff4g11/cg37/5ffffffff"]

/-- Packed bitset 60 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask60 : Nat := sunMask% [
  "317f9f193fff393f9f153fff193fff13bf5f113f5f113f1f333fff153f5f513f5f333f3f57ff5fdfffdf55",
  "7f5f577f5ff93f5f9dff9f11ff9f513f1fe06f8f482f1f681f0f513f5f791fffc8af8f400f0f4f9f0fc80f",
  "fff51f1fffffff732f2ff22f6fd89fcfc64f4f464f4ff80f4f54ffffe8g10/286f8fffffff282f0f113f5f",
  "1dffff00af0f002f0f012f0f2a2fff153f9f402f4f6f6f6f102f4f88ffcf557f5f4f7f6ff92f4f44ffff0f",
  "ff0f002f0ff04f8ff8bffff80f0ff12f4fff1ffff0af0ff00ffff10f0ff00ffff73fffff0f4ffffffff40f",
  "4ff89fcff54f4ffe4f4ff80fcff6ff0ff0ff0fff0f4f2c4f8f0c2f9f2c0fff0cffcf5f5fff0caf8f2e2faf",
  "4d4fcf0c1fff1f1f9f6c0fcf3f3fff1c0fcf8cdfff4c4fff4e4fcffc0fcf4fff8f0fffcf0c1f8fb25f8f1a",
  "3f1f3aff0f123f4f1b1fffffffff321f0f1b1fff121fff173f1f521f4fbbffaf121f4f9edfcf565f4f5fdf",
  "4ffa1f4f16ff0fffffff1b1fffffffffafafbfffffffeeffefbfbfffaeafafaeafefffffffbfbg10/eafef",
  "afafaffeafefbebfefeeefefeeefeffeafefafffafaeffafaeafafec4fdf4c6f7f6c4f5f6e6f7f5f5ffffe",
  "ef5f4c4fdfffffff4c4fff5dff5fcc4f5fefffff5f4f5fccdfdf4c4f5f6e4ffffc4f5f5cff5f4cffff4c4f",
  "5g13/2a0f0f803f6fd95fff00ff8f01ff2f898f8ff22fff351fff400f4f2b2f2f332fff889fcf444f4f464",
  "f4fffffff05ff0f46ff4f440fffbfefafefefffafafbfefafefbfbfffafafafafafafafafbfefffffbfbfb",
  "fefafffafafefffffffbfbfffffffffefffefffafefafffffbfffafbfafeff06f8ff92f1ff80f2ff02f4ff",
  "91g10/00f0ff5cf5ff00ffff73f3ff00f4ff36f2ff22f6ffffffff6ff4ff6ff4ffacfcff5ff0ff0ff4ffff",
  "fff20cf8f082f1fa80f0f222f6g13/900f0fff0f0f221fff351f1f401f5f232f2f766f6f899fffffffff46",
  "4f5ff98fcf05ff0f82ff0f002f0f335fff993fff391fff113fff19g10/99g10/111fff171fff5f9fff333f",
  "ffffffffdddfff7f7g10/99fff35ffff11ffff191fff666fcf082fffa88f8f113fdf191fffffffff000f8f",
  "012f8fffffff151f9f400fcfff6fef10ffff889fef444fcf676fcfffffff05ff8f11ff9f000f8fafefaf8f",
  "af9faf8fafafefcf9f9fffffffff8f8f8fff8f8f8f8fff9f9fdfcfcfcfffafafbfafeg21/cfff8fff8faff",
  "fefffffffa0ffcf88ff1ff8ff0f80ff4ff9ffff80ff0f80ff0fc1ff0ff2ffff95ff1fd1ff5fabff2f95ff4",
  "f98ffcfe6ff6fc6ff6ff8ffcf95ff1fafff2f80ff0ff8cfcff82f5ff80f6ff02f7ff91fffffff4ffffffff",
  "19ffff88ffff51f5ff00ffff73f7ff01fcfff9fcffccfcff66f6ffffffff4ff4ff0ff4ff00f4f706f8f5a2",
  "f1f3a3f2fffefcf593fff30ff0f98ef8f1f2f8fffffff553f1fdf2f5f332f2f112fcfbebfff54ff4f566fc",
  "ffc2f4f55ff4f90ff0f11af0f6c6f9f4c6fdf281faf082fcff91fff1cafcfffffff191f9f080fffffbfbf4",
  "81fff2f2faf180fff889fcf4f4fcf4e4fcff81fcf0cffff28ff8f080f8f205fff0cff5fa89fcf007f4f191",
  "fff00bf4f801f4f0f9fff001fff153f5f4f5f5f233f6fffffff889fcfffffff465f4ff83fcf8cffcf02ff4",
  "f001f4f346faf182f1fb86f0f10ff6fffffffd5efff106f4f756f4f142fff153f3f513f5f332f6f332f6f9",
  "8bfcff46f4f56ffcffa3f4f15ff1f10ff0f10ff1f604f8fffffff6e4f4f00af4fffffff20af0f000f0f010",
  "f0f8f8fff1f9f1fffffff232faf500f4f989fcf444f4f575f5ff80f4fbeffaf88ff8f000f0fb9ff9f197f1",
  "f3f3f1f193f7f5d7fff13ff9f113f1fd9bf9f357fff173f1f5f7f5f333f3f73ff7f99bfff777f5ffffffff",
  "b3f7f15ff1f91ff1f113f1f206f8f08ff1f280f0f8fafef1f1fff40ffff000f0f099f4f888fff571f1ffff",
  "fff632f2f100f4feeffff44cf4f666f6fffffff8fff0f02ff0f444f4f2c6f8f0def1fedbf8f04af4ffffff",
  "f24ff0f8caf8f05af0f04afff17ff1fccafcfffffff153fff8dbfcf646f4f466f4ffc2f6f06ff0fffffff2",
  "42f4f236faf092f1fffffff052f4fffffff33ff2f8b8f8f430f0f111fff1d1f1f418f4fa32f7ff10f4ffff",
  "fff4fffef4f4ffff9ff4f05ffff51ffff03ff1f684fff2faf7fa88fcf08af4f3b3fff08af4fffffff094fc",
  "f082fff1d1f7f591f5f2b2f6f19ff4f9f9fdffccf4f4f4f6ff88fcf0cff4f88ff4f480fffffffff193f1f2",
  "c3f0f1f3f5f199fff0dffff090f0f090f8f1affff3f3f3f480f4f3b3fff5f4f4f889fcf4d4fcf4e4f5ff80",
  "f4f0cff0f8fff8f280fff214f9ffb6f3f290f1f656f5g13/210f1fffffff010fff151f5f410f5f232f3fff",
  "ffff899fdf67ff7f676f7ff92f5f95ffff89ff9f898f9fff4f8ff8ff1ffa0ffff22f6ff9fffff4af0ff00f",
  "4ffffffff00ffffd1f1ff44f4ff33f3ff00f4ff89fcff44f5ff75f5ff8ff4ff4ff0ff8ff8ff08f0f"]

/-- Packed bitset 61 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask61 : Nat := sunMask% [
  "317f9f193fff393f1f113fff193fff11bf1f113f1f113f1f333fff153f1f513f5f333f3f557f5fddffdf55",
  "7f5f577f5ff93f5f9dff9f11ff1f113f1f604f8f482f1f680f0f513f5f591fffc8af8f400f0f4f1f0f400f",
  "fff51f1fffffff632f2f722f6fc89fcf444f4f464f4ff80f4f44ffffc8g10/206f8fffffff282f0f113f5f",
  "19ffff00af0f002f0f012f0f222fff153f1f402f4f6f6f6f102f4f88bfcf557f5f4f7f4ff82f4f44ffff0f",
  "ff0f002f0ff04f8ff8affff80f0ff02f4fff1ffff0af0ff00ffff10f0ff00ffff73fffff0f4ffffffff00f",
  "4ff89fcff44f4ff64f4ff80f4ff4ff0ff0ff0fff0f0f2c4f8f0c2f9f2c0fff0cffcf5d5fff0caf8f2e2faf",
  "4d4fcf0c1fff1f1f9f4c0fcf3f3fff1c0fcf8c9fff4c4fff4e4fcffc0fcf0fff8f0fff8f0c1f8f325f8f1a",
  "3f1f3aff0f123f4f1b1fffffffff121f0f131fff121fff171f1f521f4fbbffaf121f4f9a9fcf565f4f5f5f",
  "4ffa1f4f16ff0fffffff121fffffffffafafbfffffffeeffefbfbfffaeafafaeafafffffffbfbfffffffff",
  "eeafefafafaffeafefaebfefeeefefeeefeffeafefafffafaeffafaeafaf6c4fdf4c6f5f6c4f5f6e6f7f5f",
  "5ffffcef5f4c4f5fffffff4c4fff5dff5f4c4f5fefffff5f4f5fccdfdf4c4f5f4e4ffffc4f5f4cff5f4cff",
  "ff4c4f5g13/280f0f003f4f191fff00ff0f00ff0f898f8ff22fff151fff400f4f232f2f322fff889fcf444",
  "f4f464f4fffffff04ff0f44ff4f000fffafefafefefffafafbfafafefbfbfffafafafafafafafafbfaffff",
  "fbfbfbfefafffafafafffffffbfbfffffffffefffefffafefafffffafffafafafaff04f8ff82f1ff80f0ff",
  "02f4ff91g10/00f0ff54f5ff00ffff73f3ff00f4ff32f2ff22f6ffffffff4ff4ff6ff4ff88fcff4ff0ff0f",
  "f0fffffff204f8f082f1f280f0f222f6g13/000f0fff0f0f001fff151f1f401f5f232f2f766f6f889fffff",
  "ffff464f5ff88fcf04ff0f00ff0f000f0f315fff193fff391fff113fff19g10/99g10/111fff151fff5f1f",
  "ff333fffffffffdddfff777g10/91fff15ffff11ffff111fff644fcf082fffa88f8f113fdf191fffffffff",
  "000f8f010f8fffffff151f9f400fcfff6fef10ffff889fcf444fcf464fcfffffff04ff8f11ff9f000f8faf",
  "efaf8faf9faf8f8f8fafcf9f9fffffffff8f8f8fff8f8f8f8fff9f9f9fcf8fcfffafafbfafeg21/8fff8ff",
  "f8fafffafffffffa0ff8f88ff1ff8ff0f80ff4ff9ffff80ff0f80ff0f81ff0ff2ffff95ff1fd1ff5fa3ff2",
  "f90ff4f88ffcfe6ff6fc6ff4ff8ff4f95ff1fafff2f80ff0ff8cfcff82f5ff80f4ff02f5ff91fffffbf4ff",
  "ffffff11ffff88ffff51f5ff00ffff33f7ff01f4fff9fcffccfcff66f6ffffffff4ff4ff0ff4ff00f4f306",
  "f8f182f1f3a2f2fdfefcf193fff10ff0f98af8f1f2f0fffffff153f1f5f2f5f332f2f102f4fbabfff54ff4",
  "f566f4ff82f4f54ff4f10ff0f102f0f284f9f4c6fdf281f8f082fcff91fff08af8fffffff191f9f080ffff",
  "fbfbf481fff2f2faf180fff889fcf4f4fcf4e4fcff81fcf0cffff08ff8f080f8f205fff08ff5fa89fcf003",
  "f4f191fff00bf4f001f4f0f1fff001fff151f5f4f1f5f233f6fffffff889fcfffffff465f4ff81f4f8cffc",
  "f00ff4f001f4f306f8f182f1f382f0f10ff4fffffff54efff102f0f556f4f102fff153f1f513f5f332f2f3",
  "22f6f98bfcff46f4f56ff4ff83f4f15ff1f10ff0f10ff1f204f8fffffff6c4f4f002f4fffffff00af0f000",
  "f0f010f0f8f8fff1f1f1fffffff232f2f100f4f889fcf444f4f575f5ff80f4faeffaf88ff8f000f0fb9ff9",
  "f193f1f393f1f113f5f5d7fff11ff1f113f1f99bf9f113fff153f1f5f7f5f333f3f33ff7f99bfdf557f5ff",
  "ffffffb3f7f15ff1f11ff1f113f1f204f8f08ff1f280f0f8fafcf1f1fff00ffff000f0f011f0f888fff151",
  "f1fffffff232f2f100f4feeffff444f4f666f6fffffff0fff0f00ff0f444f4f246f8f0c2f1facbf8f042f4",
  "fffffff04ff0f8caf8f052f0f042fff15ff1fccafcfffffff153fff8cbfcf446f4f466f4ffc2f4f04ff0ff",
  "fffff042f0f236faf092f1fffffff012f4fffffff23ff2f898f8f010f0f111fff151f1f410f4f232f3ff10",
  "f4fffffff45ff4f4f4ffff9ff4f05ffff01ffff01ff1f284fff2f2f7fa88fcf082f4f3b3fff08af4ffffff",
  "f090f4f080fff1d1f5f591f5f2b2f6f18ff4f9f9fdffc4f4f4f4f4ff88fcf0cff4f08ff4f080fffffffff1",
  "93f1f281f0f1f3f5f191fff08ffff080f0f090f0f08ffff3f3f3f480f4f3b3fff5f4f4f889fcf4c4f4f4e4",
  "f5ff80f4f0cff0f8fff8f080fff214f9ffb2f3f290f1f456f5g13/010f1fffffff010fff151f1f410f5f23",
  "2f3fffffff899fdf67ff7f676f7ff90f5f15ffff89ff9f898f9fff4f8ff8ff1ff80ffff22f6ff9fffff0af",
  "0ff00f0ffffffff00ffff51f1ff44f4ff33f3ff00f4ff89fcff44f5ff75f5ff8ff4ff4ff0ff8ff8ff00f0f"]

/-- Packed bitset 62 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask62 : Nat := sunMask% [
  "ffffff99fffffbffdff5ffffbfffff9fff5fd7ff5ffffffff7ffffd5ffdff1ff5fbbff3fdfffdfffffdfff",
  "ffffdfff5ffdff5ffdff9ff1ff9ff7ff1febffaffffffffe7f6ff77f7ffffffffbbfffffbfbfefff2fefff",
  "ffffff3fffffffffefeffbfffffabfeff66fffe67f7ffb3f7ff7ffffeag10/bbg10/b9bfffddffdfffffff",
  "9bbf5fffffffd5g11/5fffff3bf7fffff7fbbffdffdffdff7ffffffff7fffbf7ff5ffffdfff5ff3ffdffc4",
  "feg14/d7f7fff7fffffff5fff7fffffff4ffdg12/6f5g11/dffcdfdffd4fffffefcffd4fcffeff5ffeg11/",
  "ccf9fffbf9ffcfffffcffcffffffffeefcfffbfbffdffdfffdfffffffbfffffffffbg10/efffffccg10/dd",
  "fdfffffdfffffcffe9f9fbfffbfffff5fbaff4g19/b7ff1ffffffff7ffffb7fffff3ffffbbffafffffdffe",
  "fffff6ffffdfff6ffeffcffeff9ffffffffbg36/afbfbg25/afffafefbfffffffffbfefffefffffefeg11/",
  "afafffefffbfbffeefffddffffffefdg14/eefdfdfdfdffffffffdefffddg26/dfffcffffeefffffffdffc",
  "ffdfdcfffffeg16/bb3f7ff77ffffbffffbbffbff7ff3fbfffbff7fffff7g10/bb3f3fbbfffffbbffff7ff",
  "fff77f7g11/bff7g12/efafffffffffeg19/bg11/bg15/efffffefeg23/eg265/b3ffffbb7ffffdg11/bg1",
  "0/9g17/9g24/dffffff7g10/99ffff5g12/1ffff66g10/8affff77g22/7g11/7fffff9ag16/89ffffc4fff",
  "f77g16/5fffff6dfffefefefffbfffffbfffffefeg23/efefeg11/efffffefeg27/efffffffffefffeffff",
  "fffafffcg11/efcfff4fffffff9fff1fdfff5fcfff8fffffff9fff1fffff5fbfff3fffffdfffffefffffff",
  "efff6g11/bfafff2fffff1g129/7g11/efefff3fffffffbfffffbg14/7ffffffafffffffbffffffffebfff",
  "f6ffffff6feffeffeff7ff6ff6ff2fffbf3ffc6ffffd7fdffa7feffcffcfff3fffffefcffffffffdff9fff",
  "4fffffffbfff3g10/bfffff89fffff5fffff6fcff81ffffcffffffff8ffe5fffffffffddff5fbcffcfd4ff",
  "4fbfffffffff4g20/5ff5fffff5ff7ff6g26/cffcffcffcg14/77fffff7f5fff7f7ff7ff7g14/77f5fffff",
  "dfff7ffff7ff3ff33f5ff77f7ffbffffffbfdffffffff7ffdfff7f5ff7ff1ff3ff1ff3ff1ff2ffafffffff",
  "feff4fddg10/baff2fffffffd5ffcfffffffdfff1ffffffff3ffffdfffdff9ffcff4g11/dff4ffeffeffef",
  "fcfffff9g121/acef9fffffbffcafdfcfefffbfbfffceffffbfffffffffdffdffffdfffbfffffffffefbf9",
  "fffdffffffffccg19/9f8fff9ffedfdfffffbfffffbfffffeff6ff6ffffffffeffag11/aff7fffff7ff3g2",
  "3/effffffff6ff6g11/2ffffffff7ff7fef7fefdd7f5g23/6g14/d5fffddff5ffdff5fff7fffffffdg20/d",
  "ff4g17/5ffcffffbfbf7fb8efcfdcef5g19/9fffcfffffffddff7ffffffffb7fffdbffdfffbfdffcffffdf",
  "6ffffbbffffcff4ff8ff5ffa3fffffffffdd7f5fff7fcg13/cfffffdfdfdfcdffcg14/dffffff7fffdfffd",
  "ffcdfcffddfffffff5ffd4fcffcg17/3efbffbff3ffbaf7ff7ef7g32/7fffff3af7ff3af3ffffffffbg17/",
  "bag10/bffbffbbfffffcfaff9ff5fffaffffeef6g17/7ffffffffdffffffff7fffef7ffbff3ffbffdffd9f",
  "dffeeg10/9ff4ffeff0fffffffff9f1f"]

/-- Packed bitset 63 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask63 : Nat := sunMask% [
  "ffffff99fffffbffdff5ffffbfffff9fff5fd7ff5ffffffff7ffffd5ff5ff1ff5fb3ff3fdfffdfffffdfff",
  "ffffdfff5ffdff5ffdff9ff1ff9ff7ff1febffaffffffffe7f6ff77f7ffffffffbbfffffbfbfefff2fefff",
  "fff7ff3fffffffffefeffbfffffabfeff66fffe67f7ffb3f7ff7ffffeag10/bbg10/b9bfffddffdfffffff",
  "9bbf5fffffffd5g11/5fffff3bf7fffff7fbbffdffdffdff7ffffffff7fffbf7ff5ffffdfff5ff3ff5ffc4",
  "feg14/d7f7fff7fffffff5fff7fffffff4ffdg12/6f5g11/dffcdfdffd4fffffefcffd4fcffeff5ffeg11/",
  "ccf9fffbf9ffcfffffcffcffffffffeefcfffbfbffdffdfffdfffffffbfffffffffbg10/efffffccg10/dd",
  "fdfffffdfffffcffe9f9fbfffbfffff5fbaff4g19/b7ff1ffffffff7ffffb7fffff3ffffbbffafffffdffe",
  "fffff6ffffdfff6ffeffcffeff9ffffffffbg36/afbfbg25/afffafefbfffffffffbfefffefffffefeg11/",
  "afafffefffbfbffeefffddffffffefdg14/eefdfdfdfdffffffffdefffddg26/dfffcffffeefffffffdffc",
  "ffdfdcfffffeg16/bb3f7ff77ffffb7fffbbffbff7ff3fbfffbff7fffff7g10/bb3f3fbbfffffbbffff77f",
  "fff77f7g11/bff7ff7fffffffffefafffffffffeg19/bg11/bg15/efffffefeg23/eg265/b3ffffbb7ffff",
  "dg10/bbg10/9g17/97g23/dffffff7g10/99ffff5g12/1ffff66g10/8affff77g22/7g11/7fffff9ag16/8",
  "9ffff44ffff77g16/5fffff65fffefefefffbfffffbfffffefeg23/efefeg11/efffffefeg27/effffffff",
  "fefffefffffffafffcg11/efcfff4fffffff9fff1fdfff5fcfff0fffffff9fff1fffff5fbfff3fffffdfff",
  "ffefffffffefff6g11/bfafff2fffff1g129/7f7fffffffffefefff3fffffffbfffffbg14/7ffffffaffff",
  "fffbffffffffebffff6ffffff6feffeffeff7ff6ff6ff2fffbf3ffc6ffffd7fdffa7feffcffcfff3fffffe",
  "fcffffffffdff9fff4fffffffbfff3g10/bfffff89fffff5fffff6fcff81ffffcffffffff8ffe5fffbffff",
  "fddff5fbcffcfd4ff4fbfffffffff4g20/5ff5fffff5ff7ff6g26/cffcffcffcg14/77fffff7f5fff7f7ff",
  "7ff7g14/77f5fffffdfff7ffff7ff3ff33f5ff77f7ffbffffffbfdffffffff7ffdfff7f5ff7ff1ff3ff1ff",
  "3ff1ff2ffaffffffffeff4fd5g10/baff2fffffffd5ff4fffffffdfff1ffffffff3ffffdfffdff9ffcff4g",
  "11/dff4ffeffeffeffcfffff9g121/acef9fffffbfbcafdfcfefffbfbfffceffffbfffffffffdffdffffdf",
  "ffbfffffffffefbf9fffdffffffffccg19/9f8fff9ffedfdfffffbfffffbfffffeff6ff6ffffffffeff2g1",
  "1/aff7fffff7ff3g23/effffffff6ff6g11/2ffffffff7ff7fef7fefdd7f5g23/6g14/d5fffddff5ffdff5",
  "fff7fffffffdg20/dff4g17/5ffcffffbfbf7fb8efcfdcef5g19/9fffcfffffffddff7ffffffffb7fffdbf",
  "fdfffbfdffcffffdf6ffffbbffffcff4ff8ff5ffa3fffffffffdd7f5fff7f4g13/cfffffdf5f5fcdffcg14",
  "/dffffff7fffdfffdffcdfcffd5fffffff5ffd4f4ffcg17/3efbffbff3ffbaf7ff7ef7g32/7fffff3af7ff",
  "3af3ffffffffbg17/bag10/bffbffbbfffffcfaff9ff5fffaffffeef6g17/7ffffffffdffffffff7fffef7",
  "ffbff3ffbffdffd9fdffeeg10/9ff4ffeff0fffffffff9f1f"]

/-- Packed bitset 64 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask64 : Nat := sunMask% [
  "g16/dff5ffffbfffffbfff5ff7ff7g20/7ffffbbff3fffffdg17/5g11/9ffdfffff7ff3g122/bg17/dg11/",
  "bg11/5g17/7g10/bbg41/3ffffff4g17/7f7fff7g19/6g29/dg29/5g15/ef9ffffffffcfffffcffdffffff",
  "fffefefffffbffdffffffdg55/dfffffefffdf9g14/eg80/eg11/dg45/ag33/bfffbfffffffffbg11/efeg",
  "11/afffffefffbfbffeeg11/efdg14/eeg17/eg41/eg13/dg135/eg31/bg33/efeg290/7g11/dg102/5fff",
  "f6eg16/7g23/7g47/7g17/7fffff6ffffffeg43/efeg59/efffeg269/efff3fffffffbfffffbg29/bfffff",
  "fffebg13/eg11/6fffffafffbf3fff6g11/7fffffffcfff3fffffeg17/eg29/bg11/6g23/5g16/efffffdf",
  "fdfbfffffffff5g32/7ff7g35/dg134/2ffbffffffffeff5ffdg11/aff2ffffffff5g35/bffeg23/eg11/d",
  "g122/cef9ffffffffcefdfefefffbfbffffeg36/efbfbfffdg31/eg180/d7g70/dg17/dff5g23/eg29/dg1",
  "5/6g13/5ff9ff7ffb3g17/7fdg13/eg11/edg24/7g10/eg44/bg14/7ff7g38/7fffffbbf3g44/bbfffffcf",
  "bfffffffffeg34/dg17/bffbffbffffffbg25/afffffffff9f9f"]

/-- Packed bitset 65 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask65 : Nat := sunMask% [
  "fffffffdffffffffdff7ffffbfffffbfff7ff7ff5g20/7ffffbbff3fffffdfffffdg11/dffdff5ffdffbff",
  "5fffff7ff3ffbg14/7fffff7ffffffffbffffffffbfffff7g11/3g14/bg17/7ff7ffbfffff7fffffbg11/b",
  "g17/dffdffffffffbg11/5g17/7ffffffff7ffbfffffdfffff7ffffffff7g17/7ff3ffdg23/7g23/6g29/d",
  "g29/7g17/9fffff9ffffffffcffcffffffffeffffffffbffdg14/bg20/efffffdg11/dffdg11/efffff9g1",
  "1/dg29/dg35/dg17/effeffdffeg82/afffbg23/eg11/afffffefffffbffefffffdffffffffdg14/efffff",
  "fffdffffffffdg32/dg17/dffcfffffcg134/bg65/eg290/7g77/dg17/dfffff7g17/7g17/7g23/7g35/9g",
  "11/7g17/5g118/efffeg25/efff4g11/3fffff5g17/5g11/3fffffdg17/6g11/bfefff2fffff1g242/dfff",
  "ffdffdg11/cg35/bg14/bfffff9g14/cff9g34/bffffff7ff5fbfffffffff7g23/5ffffffff7ff6g26/eg2",
  "3/7g17/7g41/7fffff7g35/7fffff3fffff7fffff2ffbg26/aff3ffffffff7g14/3ffffffff3g11/bffeff",
  "6g14/7ffeffeffeffefffffbg122/cff9fffffbfffffdfefffffbfffffeeg26/bg11/bfbfffdffffffffcg",
  "22/eg138/dg41/dffffffff7g38/dff7g20/cffffbfff7fbfffdffcff5g23/eg20/bffffffffdfffffdffc",
  "g17/dff7ffafffffag11/dffffffffdg23/dfedg35/eg14/dffdffdffcg35/7ff7g38/7ffffffff7g53/bf",
  "f9ff5g11/6g17/7ffffffffdffffffff7g11/3ffbffdffdffdg14/9ff5ffeff2g11/5f"]

/-- Packed bitset 66 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask66 : Nat := sunMask% [
  "3fff9f7dffffbfffdf37ffff3bffff3bff7f77ff5fffffff77ffff7fff5ff5ff7f33ff3fffffdg20/9ff5f",
  "bdffbff1ffbff1ff1ff0g14/4ff3g11/bffbfffff0fffff0g11/1ffffffffbff2ffbffeffffffffeffcff7",
  "ff5ff8ff5ffcfffffag11/8ffcg11/cffbg11/bff7ff2ffcff1ff4g14/6ffffffff6ffag11/5ff5fffff7f",
  "f9ff5ff4ffffffff6ff4ffcfffffdg11/cg17/7g11/4g17/6g11/cg11/4g17/6g11/4f2cffff3fff9f2fff",
  "ff7effff7fffff2fffbf6fffaf7dffdf7fffff3fff9ffdffef3fffffbeffcfffffff7cg11/dffdf7fffefe",
  "fffeffcffcfb3ffff3bff1f3ffffff3g16/73ff1fbbffff77ffff7fff7f77fffffbffbfffffdg17/5fffff",
  "5f37ff3ffffffffbg10/bg23/bfffbfeeffeg20/effffafffbffeffeffffffffeffeffeffefffffffafffb",
  "fbeffeffeffaffeffdg11/7f7effff7g11/7effdfffffff7dffff7ffffffcff7g19/7eff5ffefffffcff5f",
  "7cff7f7cfffffcff7g13/3fff5ff3fffffbffff3bffbfffff7fb9ff9ff7g11/dffff3bff3g13/75fffff7f",
  "f5fffffff3fff3f77ff7g11/ag35/ag53/eg23/efffff9ffdff1g26/7fffffdff5g11/3ff5fffff7ff3g20",
  "/7ff5ffffffffdffbff5ff7fffffff20ff9fffffffafff5f62g17/bff9fffff0f7fffffffff1fffffff27f",
  "f2ffeffeg14/6ff5ff9ffdf2fff2fafff2ff5ff0f3bg10/3fffff33ffff7bg11/bg16/bg11/b3g29/9ffff",
  "35ffff71fffffdffffefffcfffffffafffcf3bffff3bg16/2dff8g11/df6dg22/7dffcg19/7dfffff9ff8f",
  "efffafffffdfffffffeg21/8fffffag11/dfffffeg11/eg25/efffafefffefffffffaaffeffdffffffff4f",
  "bbfffffbffffabff3feeff4ff9ff1fffffffbfff1ffdff7ffbff3fbfffcffffffffeff7ffeff6fffffdfbd",
  "ff3fafff2ff8ff1g122/2fffffbg17/bfffffbfffffag35/bg23/eg11/2g10/7dffff7dffdf2fffef2bg10",
  "/3g12/9ff9f7dffffffffbf6dffff2fffaffbg10/7fffcfffffcff9ffff2dffff2fffaff9ffffe6g10/aff",
  "fcf26ffff3fffff6fff7fe6ff4g13/3fff5f6fff7f6fff6g26/effffeeffef26ff6ff6ffcff4ffeff9ff1f",
  "ffff6ff6g17/2ffcff5ff4g11/3ff5ff7g11/effffffffcffcffffffffefffff5ff3ff2ff2ff0ff1fe2ffa",
  "fffffffefff6fb3g10/abffbffffffff7ff7fffffffbfff3fffffffe3fffffeffeffffffff6ff6ffffffff",
  "eff7fbeffeg11/bg121/acffffffffbfafffdfag11/efffffeeffdfadffdffdffffffff9g13/bfffdfffff",
  "fffcffdg13/afffbfeffffffeffdg121/63ffafb9g10/ag17/ebff8ffbff8fffffff3fff1f65ffffa3ffff",
  "fbffcg11/effffffff9ffdf25g11/3ff1fefffffbfffffafffcfaaffffbbg16/abffcffdffffbg12/bffff",
  "fbffcffffffffcffcfffffefffffffacffeffffffff8g11/dffffefffcg19/efffcfedg17/dg14/cg14/ef",
  "fdffcfffffcffeg13/b1ff9g13/77g29/7ffff3ffffff5ff7f3bff3g13/77ff7g11/7fbdffffb9ffbff9ff",
  "9fffff8ff9ff5ffffffff6fffffbffffffff3ff2ff4ffffffff5ffffffff3ff4ff6ff7ff3ffaffcg17/7ff",
  "8ffdff4fffff8ffefffff4f"]

/-- Packed bitset 67 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask67 : Nat := sunMask% [
  "ffffbg11/dff7ffffbfffffbfff7ff7ff5g17/5ff5ff7fb3ff3fffffdg20/9ff5ffdfffff1fffff1ff3ff3",
  "g14/7g14/bffffffffbfffff7g11/3g14/bg17/7ff7ffbff7ffffffffbg11/bg29/bg11/5ff7g14/7fffff",
  "fff7g14/7ffffffff7ffffffff5ffffffff7ff5ffdfffffdg29/7g11/6g17/6g11/dg11/5g17/7g23/9g23",
  "/bfffffbffdg14/bg26/cg11/dffdfffffefffffefffffdg11/5g26/7ff5ffffffff7g26/dg17/7fffff5g",
  "53/bg31/afffbg14/effefffffeg11/bfffffeffeffbffeg14/7g23/dffffffffdg38/7g11/5ffcff7ffcf",
  "ffffcg16/bfff5ff7fffffbffffbbffbfffff7ffdfffff7g16/bbff3g14/5fffff7ff7g11/3ff7g14/bg89",
  "/eg145/eaff9fffffffbfff5feeg20/9fffff6g19/afff2g20/efffffbffdfffff3fefff6fffff5g20/7g7",
  "7/dfffff7fffff5g10/eg11/bg29/eg18/dg23/dg23/dfffffdffffffffbfffffdg29/dg79/eg33/3fffff",
  "5fffff7g11/1fffff7fffff3fffffdg17/6g11/bfefff2fffff1g218/eg11/6g11/dfffffdffdfbfffffeg",
  "39/bfffffffafffaffbg14/cfffffcff9g14/affdg16/bffffff7ffffbfffffffff7g19/bfff5fffff7fff",
  "ff6g26/eg17/6fffff7fffffbff1fffff7ff7g17/7ffdff7ff7g11/3ff7ff7g23/dg14/7ff3ff3ff3ff3ff",
  "1ff2ffbg26/bffbffffffff7g14/3ffffffff3g17/6ff6g11/7ffeffeg11/bg121/acffffffffbfffffdfe",
  "g11/eg12/dfffffdffffffff9g13/bfffdffffffffcg20/bfeg132/7fffffdg32/dg17/dff5g14/dg20/df",
  "fdff7g11/7g10/bfffffffffdffeg26/efffffffbg12/bfffffbffdffffffffcffcg14/dg11/8g11/dffff",
  "ffffdg23/dfedg17/dg32/dffdfffffcg17/7g17/7g41/7g62/bff9ff5ffffffffefffffbg14/7ffffffff",
  "dffffffff3ffdff6fffff3ffbffdg20/9ffdffeg14/5f"]

/-- Packed bitset 68 in the quad geo6r09neg y certificate. -/
noncomputable def certificateQuadGeo6R09NegYMask68 : Nat := sunMask% [
  "7g17/77ffffbfffff3bfffff7g10/7g12/dffff33g29/dffffbffffff3fffff3fffffbg14/5g14/bffffff",
  "ff1fffff4g11/1ffffffffbff2fffffeg11/dff7ff5ffcff5ffcfffffbg26/dg14/bff7ffbffdff5ff5g14",
  "/6g11/eg11/5ff5fffff7ffdffdff4g32/dg29/4g29/cg11/5g17/7g11/5ffdffffffff9g23/bfffffbffd",
  "ffdg11/9g14/eg11/cg11/dffdfffffefffffeffdfffff7ffff7fff5f7ffffff7g17/7ff5fffffff77g10/",
  "7g33/7fffff5g25/bg23/bfffbg31/afffbffeffeffffffffeffeg13/afffffffffeffeffbfffffdg11/7g",
  "23/dfffffff7g35/7eff7ffefffffcff5f7dff7f7dfffffcg16/7fff5ff7g10/7fffffffff7ffffffff7g3",
  "5/dfffff7ff5fffffff7fff7f77g50/bg53/eg145/b9ff9fffffffefffff77g17/bffbfffffff7g17/27ff",
  "2ffeffeg14/6fffffdffdf3fff7fafff2ff5ff1f7g17/77g47/7g29/dffff7fffff75fffffdg164/9g17/d",
  "g62/bg14/5g13/bbff3fffffdffdff5fffffffbfff1ffdff7ffbff3fbfffeg11/7fffff6fffffffbdff7fa",
  "fff2ff9ff1g122/3fffffbg17/bfffffbfffffbg35/bg23/eg11/7g16/7dffdf7g17/7g15/dg11/bf6dfff",
  "f2fffag13/7fffefffffcffdffff2fffff2fffaff9fffff7g16/77ffffbfffffffff7g19/bfff5f7fff7f7",
  "fff6g26/efffffeffef37ff6ff6fffff5fffff9ff1fffff7ff7g17/3ffdff5ff5g11/3g17/effffffffcff",
  "cffffffffefffff5ff7ff7ff2ff0ff1ff3ffbfffffffeffffff7g11/bffbg23/bfffffffe3fffffeg11/6f",
  "feffffffffefffffeffeg11/bg121/bdg28/efffffffffdffdffdg11/9g13/bfffdffffffffcffdg13/eff",
  "fffeffffffeffdg127/b9g29/bffbfffffcfffffffbfff9f6g12/bffcg11/eg13/25g11/3ff1fffffffbff",
  "fffefffdg25/efffcffdffffbg12/bfffffbffdffffffffcffcg13/bdg11/8g11/dffffefffdg44/dg29/e",
  "ffdffcfffffcg17/5ffdg13/77g29/7g16/7g57/bff9ff7ffffffff7fffffbffffffff7ff7ff5ffffffff5",
  "ffffffff3ff4ff6ff7ff3ffaffcg17/7ffffffff4ffffffffefffff5f"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R09NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R09NegYMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R09NegYMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R09NegYMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R09NegYMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R09NegYMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R09NegYMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R09NegYMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R09NegYMask8
private noncomputable def m9 : Nat := certificateQuadGeo6R09NegYMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R09NegYMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R09NegYMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R09NegYMask12
private noncomputable def m12c0 : Nat := certificateQuadGeo6R09NegYMask13
private noncomputable def m13 : Nat := certificateQuadGeo6R09NegYMask14
private noncomputable def m14 : Nat := certificateQuadGeo6R09NegYMask15
private noncomputable def m15 : Nat := certificateQuadGeo6R09NegYMask16
private noncomputable def m16 : Nat := certificateQuadGeo6R09NegYMask17
private noncomputable def m17 : Nat := certificateQuadGeo6R09NegYMask18
private noncomputable def m18 : Nat := certificateQuadGeo6R09NegYMask19
private noncomputable def m19 : Nat := certificateQuadGeo6R09NegYMask20
private noncomputable def m20 : Nat := certificateQuadGeo6R09NegYMask21
private noncomputable def m21 : Nat := certificateQuadGeo6R09NegYMask22
private noncomputable def m22 : Nat := certificateQuadGeo6R09NegYMask23
private noncomputable def m22c0 : Nat := certificateQuadGeo6R09NegYMask24
private noncomputable def m22c450 : Nat := certificateQuadGeo6R09NegYMask25
private noncomputable def m23 : Nat := certificateQuadGeo6R09NegYMask26
private noncomputable def m24 : Nat := certificateQuadGeo6R09NegYMask27
private noncomputable def m25 : Nat := certificateQuadGeo6R09NegYMask28
private noncomputable def m26 : Nat := certificateQuadGeo6R09NegYMask29
private noncomputable def m27 : Nat := certificateQuadGeo6R09NegYMask30
private noncomputable def m28 : Nat := certificateQuadGeo6R09NegYMask31
private noncomputable def m29 : Nat := certificateQuadGeo6R09NegYMask32
private noncomputable def m30 : Nat := certificateQuadGeo6R09NegYMask33
private noncomputable def m31 : Nat := certificateQuadGeo6R09NegYMask34
private noncomputable def m32 : Nat := certificateQuadGeo6R09NegYMask35
private noncomputable def m33 : Nat := certificateQuadGeo6R09NegYMask36
private noncomputable def m34 : Nat := certificateQuadGeo6R09NegYMask37
private noncomputable def m35 : Nat := certificateQuadGeo6R09NegYMask38
private noncomputable def m36 : Nat := certificateQuadGeo6R09NegYMask39
private noncomputable def m37 : Nat := certificateQuadGeo6R09NegYMask40
private noncomputable def m38 : Nat := certificateQuadGeo6R09NegYMask41
private noncomputable def m38c0 : Nat := certificateQuadGeo6R09NegYMask42
private noncomputable def m39 : Nat := certificateQuadGeo6R09NegYMask43
private noncomputable def m40 : Nat := certificateQuadGeo6R09NegYMask44
private noncomputable def m41 : Nat := certificateQuadGeo6R09NegYMask45
private noncomputable def m42 : Nat := certificateQuadGeo6R09NegYMask46
private noncomputable def m43 : Nat := certificateQuadGeo6R09NegYMask47
private noncomputable def m43c0 : Nat := certificateQuadGeo6R09NegYMask48
private noncomputable def m44 : Nat := certificateQuadGeo6R09NegYMask49
private noncomputable def m44c0 : Nat := certificateQuadGeo6R09NegYMask50
private noncomputable def m45 : Nat := certificateQuadGeo6R09NegYMask51
private noncomputable def m46 : Nat := certificateQuadGeo6R09NegYMask52
private noncomputable def m47 : Nat := certificateQuadGeo6R09NegYMask53
private noncomputable def m48 : Nat := certificateQuadGeo6R09NegYMask54
private noncomputable def m49 : Nat := certificateQuadGeo6R09NegYMask55
private noncomputable def m50 : Nat := certificateQuadGeo6R09NegYMask56
private noncomputable def m51 : Nat := certificateQuadGeo6R09NegYMask57
private noncomputable def m52 : Nat := certificateQuadGeo6R09NegYMask58
private noncomputable def m53 : Nat := certificateQuadGeo6R09NegYMask59
private noncomputable def m54 : Nat := (sunMask% ["g3600/"])
private noncomputable def m55 : Nat := (sunMask% ["g3600/"])
private noncomputable def m56 : Nat := certificateQuadGeo6R09NegYMask60
private noncomputable def m56c0 : Nat := certificateQuadGeo6R09NegYMask61
private noncomputable def m57 : Nat := certificateQuadGeo6R09NegYMask62
private noncomputable def m57c0 : Nat := certificateQuadGeo6R09NegYMask63
private noncomputable def m58 : Nat := certificateQuadGeo6R09NegYMask64
private noncomputable def m59 : Nat := certificateQuadGeo6R09NegYMask65
private noncomputable def m60 : Nat := (sunMask% ["g3600/"])
private noncomputable def m61 : Nat := (sunMask% ["g3600/"])
private noncomputable def m62 : Nat := certificateQuadGeo6R09NegYMask66
private noncomputable def m63 : Nat := certificateQuadGeo6R09NegYMask67
private noncomputable def m64 : Nat := certificateQuadGeo6R09NegYMask68
private noncomputable def m65 : Nat := (sunMask% ["g3600/"])
private noncomputable def m66 : Nat := (sunMask% ["g3600/"])
private noncomputable def m67 : Nat := (sunMask% ["g3600/"])
private noncomputable def m68 : Nat := (sunMask% ["g3600/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [82018, 40274, 37837, 37269, 52744, 146, 40292, 129949, 246899, 30944, 40789, 117, 80336,
    127060, 100655, 49511, 50764, 9247, 232092, 160461, 200155, 35297, 242810, 63278, 158874,
    136153, 50736, 22624, 219456, 235645, 22826, 27552, 91413, 246917, 119840, 251513, 119873,
    127186, 53943, 34797, 40956, 113820, 55027, 9407, 34832, 164300, 88426, 103376, 164382,
    226075, 127263, 9575, 200183, 63665, 37236, 111854, 181311, 242917, 38353, 34436, 9989, 9618,
    38407, 234823, 23831, 318459, 524, 120026, 91010, 51117, 39136, 1255, 160537, 215099, 234868,
    23050, 86645, 100352, 23684, 117878, 262530, 249214, 120458, 89704, 173151, 214241, 64135,
    175582, 120358, 86701, 55561, 202434, 36112, 10256, 28405, 111592, 185212, 37605, 48330,
    86936, 38525, 130387, 76551, 56031, 155481, 145700, 265293, 120383, 323358, 222179, 120225,
    1552, 77937, 1061, 64637, 1177, 164730, 219935, 64177, 91724, 83382, 265275, 38769, 33710,
    300114, 24286, 10847, 84070, 720, 118008, 11045, 247070, 136922, 272804, 120406, 202554,
    56681, 196601, 10456, 243016, 55985, 127986, 200883, 51706, 41389, 55841, 155187, 51232,
    134186, 261642, 163494, 2720, 215532, 275282, 57148, 38850, 276323, 38498, 24310, 219712,
    159041, 207050, 11163, 185884, 210103, 275807, 41443, 2401, 56310, 83788, 249077, 131921,
    2017, 82417, 65821, 130454, 65942, 137726, 215717, 165418, 260809, 152118, 65481, 38988,
    12389, 278834, 105056, 104689, 11364, 39318, 39337, 258637, 263348, 241220, 243365, 176436,
    165188, 159381, 137949, 160950, 34348, 243130, 41492, 312993, 206732, 206425, 42045, 131891,
    53284, 271107, 38796, 23974, 13004, 247312, 236097, 2396, 131799, 100381, 137357, 250302,
    343851, 166720, 103832, 102876, 121319, 209188, 2041, 102627, 48526, 249339, 267435, 236868,
    222534, 121086, 166193, 121950, 185567, 121997, 341794, 240865, 236774, 325565, 260876,
    103607, 251080, 3631, 216146, 4518, 13418, 303746, 145972, 226642, 265781, 68255, 276428,
    123166, 242050, 201405, 156482, 138830, 43872, 78753, 159617, 37485, 276469, 1579, 65027,
    32219, 92603, 65199, 266045, 98675, 127631, 102608, 145860, 38168, 2510, 36190, 221975,
    267417, 170676, 241278, 137740, 54104, 87421, 109863, 132324, 25436, 247502, 203236, 103580,
    290893, 135188, 78292, 43284, 32334, 252918, 186229, 211031, 15349, 66850, 15374, 273004,
    200241, 39472, 92374, 186255, 222449, 251616, 148268, 226914, 312680, 98750, 58400, 43832,
    222464, 58469, 51526, 3881, 152161, 3927, 223441, 220227, 201700, 156316, 170799, 225041,
    207288, 106439, 195518, 68149, 119785, 52077, 52086, 211385, 68812, 24741, 198049, 101348,
    34022, 275297, 13836, 89854, 43678, 32531, 172845, 12839, 138769, 285245, 106744, 236790,
    276357, 294748, 40546, 276442, 132182, 289223, 30574, 118466, 67592, 57631, 81079, 191616,
    1901, 131841, 306187, 226811, 105166, 205707, 115093, 25613, 185981, 105261, 276483, 163594,
    176545, 92332, 57313, 203147, 42453, 248916, 200770, 78322, 122267, 51508, 101300, 242372,
    210202, 175731, 152157, 58854, 3813, 68581, 85693, 166819, 32440, 121669, 132435, 267619,
    258821, 114602, 102268, 260931, 257916, 48581, 53169, 106325, 110213, 37446, 2955, 118100,
    198300, 276412, 38901, 4124, 213809, 66246, 106515, 221861, 12720, 42820, 122529, 123081,
    265437, 78616, 106576, 85699, 173608, 211402, 284888, 270137, 173626, 84371, 123237, 122766,
    99014, 12875, 39673, 39759, 251178, 53523, 101550, 25213, 132309, 275853, 15199, 122070,
    121630, 276345, 80719]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [13217, 159451, 247552, 250819, 66130, 83891, 261928, 132467, 4642, 42612, 57492, 156270,
    253079, 112817, 138951, 224369, 232914, 153936, 279858, 111332, 34000, 132501, 32490, 123092,
    191769, 247637, 114854, 102548, 186311, 15748, 161942, 186353, 113102, 107076, 115926, 204013,
    260974, 358690, 211635, 139303, 350020, 273084, 349825, 285508, 342296, 190481, 276549,
    216443, 276575, 249636, 5120, 297860, 167032, 237413, 244261, 204127, 221872, 300728, 259092,
    148673, 276613, 118551, 271423, 349963, 340327, 262400, 259284, 233366, 280153, 355527,
    167359, 208071, 91215, 216759, 208107, 360350, 101949, 172944, 193151, 44532, 273344, 272617,
    157146, 107670, 211585, 331041, 5762, 186688, 273446, 281544, 182245, 197102, 276726, 202858,
    52885, 256537, 94971, 70918, 342412, 320209, 32895, 123413, 264156, 29484, 336548, 190677,
    357377, 237140, 313954, 271527, 302659, 285821, 135448, 251354, 364103, 360221, 59546, 291745,
    267072, 211203, 6257, 337057, 103212, 196643, 182380, 244857, 128792, 140233, 238930, 45077,
    309055, 251381, 310574, 273554, 329474, 193367, 273580, 167841, 178942, 123933, 276927,
    123980, 236930, 323115, 303138, 71867, 211270, 354411, 276979, 261113, 326119, 346957, 72014,
    344561, 45738, 88645, 271801, 285857, 326704, 349533, 168063, 280614, 30684, 140672, 204731,
    220888, 221701, 146252, 327342, 272560, 308040, 187179, 326745, 140739, 280687, 158051,
    277049, 45983, 248038, 277061, 60069, 277072, 187239, 124361, 258070, 36790, 329547, 262842,
    298556, 301179, 262464, 299465, 217838, 268761, 202893, 198825, 154846, 245353, 355774,
    314914, 323762, 124642, 273874, 316731, 96071, 277135, 179283, 262506, 140947, 136412, 289870,
    358375, 60633, 235362, 153847, 60938, 342567, 317775, 18936, 360430, 250016, 245651, 8073,
    96522, 131496, 283793, 264363, 277209, 280782, 61287, 284791, 242530, 277257, 326874, 282169,
    357208, 96807, 150663, 199210, 168714, 265893, 125439, 46877, 317085, 314598, 360459, 363846,
    73256, 144656, 277375, 223174, 316648, 288338, 125593, 302488, 218249, 277439, 353964, 323959,
    153863, 277475, 88090, 73539, 174913, 97240, 277555, 245996, 277574, 169277, 214765, 352353,
    277616, 146362, 277635, 300168, 97487, 274863, 269491, 107818, 151131, 40624, 180257, 274261,
    133245, 188029, 326921, 260345, 62351, 294631, 74144, 213300, 235399, 218796, 246288, 310349,
    274313, 229490, 246316, 292757, 326975, 327262, 274322, 246326, 180432, 142114, 180499,
    234544, 108232, 239842, 327002, 288564, 234595, 108304, 241567, 359772, 266721, 182817,
    250131, 117341, 205891, 296235, 288608, 108435, 234627, 282367, 85809, 142267, 180659, 277721,
    218964, 37054, 119470, 119482, 214662, 235436, 344717, 88826, 364063, 110972, 196547, 346189,
    137106, 274392, 85184, 265997, 342646, 277747, 288863, 307169, 318440, 117493, 180876, 313640,
    108919, 199814, 27237, 279239, 47720, 260612, 313565, 21674, 74737, 194869, 279252, 194950,
    52454, 229803, 194961, 277860, 342014, 339955, 327072, 266803, 265122, 200752, 277887, 277894,
    313329, 293538, 255890, 169726, 221324, 169748, 341863, 47955, 277923, 175247, 336088, 169851,
    27365, 327139, 33460, 269859, 197240, 191279, 324802, 22021, 279697, 85254, 274469, 277980,
    136121, 142916, 133598, 49449, 142993, 229938, 113730, 109505, 272250]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [43, 261381, 30941, 27467, 22297, 27593, 126976, 29847, 27472, 89, 158862, 75494, 40804, 31055,
    119825, 397, 75512, 48246, 37843, 127003, 30992, 127154, 91511, 258492, 31077, 224032, 54567,
    85303, 33742, 83134, 258502, 27628, 34202, 235663, 53925, 89241, 83161, 50902, 98436, 261600,
    23554, 335, 75662, 104200, 64611, 176294, 537, 181291, 75696, 82060, 506, 146662, 302055,
    185080, 99572, 314612, 109598, 215200, 91835, 232004, 100722, 211008, 224024, 83200, 31351,
    89137, 111898, 83306, 219530, 32198, 120184, 38199, 223554, 230854, 86771, 51666, 55959,
    104975, 251604, 1096, 11114, 31448, 197657, 64081, 120526, 49543, 38566, 164659, 171000,
    54059, 38605, 209123, 279288, 31265, 90945, 1035, 10240, 164737, 23707, 28767, 219676, 213710,
    41334, 309318, 241999, 41101, 134916, 10199, 64490, 134156, 30061, 170376, 33678, 111986,
    159093, 295140, 32383, 55784, 76042, 241185, 10854, 144863, 88941, 111138, 37628, 42079,
    224851, 251726, 56835, 53109, 241577, 197876, 57926, 14456, 223676, 181596, 143368, 119207,
    4732, 263486, 24256, 86334, 112246, 101427, 114341, 55607, 75830, 164683, 120621, 247046,
    55870, 77233, 226227, 275333, 196192, 161060, 166047, 252987, 166712, 183070, 127765, 120653,
    303264, 247104, 65362, 261295, 143188, 120814, 42137, 146601, 91965, 121404, 133714, 33755,
    105025, 87234, 317095, 185331, 285192, 243158, 57190, 115136, 122199, 105306, 3585, 248972,
    210176, 36327, 192318, 100404, 147945, 14579, 105399, 36061, 131414, 171324, 249487, 25644,
    147618, 258853, 49996, 24644, 128536, 14802, 266116, 90312, 147699, 278602, 201422, 203839,
    203713, 207368, 293230, 31796, 100801, 159009, 222235, 170497, 80635, 64885, 185475, 87007,
    100995, 54074, 127727, 56777, 232412, 249462, 120669, 155750, 144484, 43123, 134966, 243327,
    85944, 29014, 261871, 137389, 272976, 130322, 104863, 129985, 130360, 37990, 252751, 260821,
    114254, 236003, 57165, 25372, 166293, 138386, 90108, 267538, 135021, 100034, 58018, 222366,
    58054, 39389, 247548, 122167, 163521, 33982, 176886, 37694, 176575, 98941, 80735, 261491,
    93746, 43442, 58792, 176959, 4582, 57347, 15434, 93188, 83727, 101744, 165612, 165621, 231518,
    262702, 159511, 25655, 93874, 121691, 93229, 262348, 258837, 68642, 165680, 253411, 144721,
    39571, 226493, 177034, 265416, 105610, 253350, 258585, 251165, 84408, 129705, 224899, 4292,
    176735, 58652, 32157, 323557, 214448, 36556, 111229, 313852, 261537, 340301, 184315, 16087,
    261004, 148662, 171793, 263681, 294790, 139595, 249673, 262390, 359422, 107408, 208049,
    279145, 116959, 262422, 259334, 278186, 44752, 117022, 146073, 152328, 251286, 71004, 274587,
    336983, 210339, 238841, 186902, 362975, 250892, 95279, 271612, 95397, 242433, 87945, 259557,
    124036, 128883, 145122, 131483, 140784, 254566, 323748, 201845, 314992, 259891, 234093,
    270985, 269095, 60820, 60956, 351778, 81900, 33055, 311770, 309295, 308211, 278259, 223143,
    260108, 237825, 199425, 231079, 20574, 292788, 97759, 255382, 20842, 180595, 99891, 180636,
    99917, 191536, 117375, 172522, 50121, 117427, 356740, 50138, 111461, 142487, 119488, 21639,
    237163, 133463]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, -4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [29958, 249173, 40836, 232504, 85428, 23004, 34780, 109572, 478, 30989, 63177, 99536, 318935,
    54368, 667, 175633, 100339, 88731, 54937, 22613, 83229, 226050, 103488, 23352, 86850, 173101,
    103794, 119927, 27575, 80256, 9513, 83731, 27868, 136911, 104539, 37291, 158946, 145488,
    104922, 38483, 91907, 64034, 236598, 250458, 35369, 209817, 83363, 203623, 89729, 176466,
    101583, 104832, 129614, 42331, 248986, 36363, 247234, 119914, 40407, 32174, 155290, 104546,
    87095, 76370, 1628, 828, 31689, 165155, 77287, 232676, 185490, 185508, 3419, 144272, 152752,
    120818, 56480, 170728, 99733, 53135, 121206, 243359, 252777, 58694, 56662, 121605, 39345,
    203764, 33960, 57338, 128316, 247231, 36041, 205684, 28314, 159566, 135283, 263420, 13966,
    206413, 160689, 247669, 128675, 237206, 69519, 107139, 116285, 317540, 265833, 247890, 359339,
    241410, 130715, 346500, 325805, 205443, 318073, 85090, 359842, 255663, 312907]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, -8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [22313, 219432, 249173, 29958, 37649, 219417, 91843, 85428, 478, 54368, 99536, 55089, 144830,
    63177, 109572, 175633, 100339, 64478, 103794, 54937, 232504, 159327, 103488, 27868, 23352,
    104539, 152016, 237272, 9513, 83731, 250458, 27575, 104922, 40407, 38483, 32174, 104487,
    136911, 91907, 76370, 219662, 23403, 38182, 31689, 89729, 77287, 57685, 153315, 260761,
    129614, 11943, 248986, 36363, 148005, 173902, 246959, 155290, 87095, 1628, 10043, 64034,
    219578, 165155, 282541, 51394, 185490, 128039, 185508, 176466, 2554, 101033, 120818, 41728,
    258618, 191636, 243359, 56662, 203764, 247231, 36041, 215867, 243900, 133786, 12742, 206413,
    25990, 247669, 237206, 69519, 107139, 116270, 116285, 317540, 16587, 265833, 359339, 241410,
    278192, 130715, 325805, 194562, 33394, 318073, 342991, 246389, 85090, 47594, 359842, 312907]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, -8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [22313, 49465, 109531, 219432, 29958, 53970, 37649, 50807, 85428, 27601, 215107, 155147, 478,
    127106, 64478, 229963, 100339, 667, 55346, 30989, 54937, 158946, 152016, 119914, 9513, 48318,
    63439, 83248, 109622, 215042, 27868, 209817, 37291, 176466, 195379, 83731, 104487, 136911,
    250458, 83363, 203623, 89729, 77287, 101583, 269948, 160689, 120005, 104922, 136199, 120734,
    32174, 23375, 1628, 64034, 219578, 165155, 185490, 101033, 50439, 151976, 56480, 173797,
    109855, 191636, 121206, 4478, 128316, 36041, 113870, 148005, 215867, 159566, 215890, 243900,
    171404, 135283, 263420, 13966, 206413, 69519, 116285, 160869, 351905, 278192, 174598, 204874,
    73042, 346500, 237584, 219034, 47594, 49318, 312907]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, -8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [75379, 219432, 155147, 249173, 53974, 75989, 40836, 109531, 49465, 215107, 23004, 34780,
    127106, 22613, 30989, 667, 30179, 83229, 109622, 173101, 181345, 9513, 48318, 34457, 104539,
    37291, 203623, 195379, 158946, 104922, 1678, 83731, 27868, 152016, 76116, 236598, 828, 35369,
    83363, 181312, 89729, 101583, 50439, 53135, 121605, 128316, 278728, 247234, 120005, 23375,
    104487, 77287, 11543, 232676, 144272, 83661, 152752, 101033, 56480, 170728, 99733, 121092,
    129614, 121206, 222291, 241630, 260778, 57336, 113870, 135283, 13966, 206413, 128675, 267701,
    274918, 107139, 70261, 298060, 86731, 135459, 150521, 234050, 204874, 239829, 205443, 318073,
    252253, 213496]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, -8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [43, 52905, 27593, 126976, 29847, 27472, 89, 22313, 37649, 48158, 397, 30992, 9332, 119825,
    54368, 219417, 260, 222159, 29958, 127154, 235659, 27628, 98436, 27601, 164248, 258492, 85428,
    335, 54937, 33742, 34202, 109572, 85303, 83161, 86771, 246959, 214889, 100339, 82060, 314625,
    119707, 104975, 104539, 91835, 537, 109598, 111085, 251606, 41334, 89137, 64478, 23577,
    100722, 478, 263213, 185056, 232372, 38566, 11114, 55346, 29949, 232004, 230854, 163285,
    31448, 260748, 120526, 144830, 211008, 120005, 242953, 134916, 32174, 76042, 793, 111986, 753,
    31265, 49543, 104922, 55607, 250458, 75859, 242879, 120734, 112246, 114341, 104424, 104487,
    64490, 136911, 152016, 76370, 88941, 219578, 309318, 159327, 101100, 55784, 10199, 75830,
    222235, 144863, 1096, 1628, 282541, 33755, 131192, 269948, 256233, 86334, 50934, 101427, 1035,
    241185, 120621, 10854, 170362, 164737, 37628, 28767, 56178, 113841, 155601, 49666, 65123,
    42079, 224849, 295140, 51468, 129985, 49682, 37990, 105027, 25372, 197882, 105341, 93746,
    4582, 105399, 93188, 303810, 263486, 122482, 278602, 14047, 58664, 41101, 24256, 50283, 87095,
    170388, 165155, 102591, 165175, 65060, 77233, 184624, 11175, 160619, 81113, 37357, 185475,
    56777, 183070, 176466, 261295, 143188, 120814, 43123, 162683, 53109, 260761, 252343, 184229,
    260821, 185341, 85956, 243158, 243178, 191636, 104866, 183640, 166293, 39345, 267538, 159430,
    39389, 37694, 102229, 235057, 281799, 232720, 4478, 237952, 147945, 138551, 36041, 113862,
    131414, 148005, 13470, 13554, 215890, 68642, 253411, 29212, 106403, 25754, 153816, 4057,
    128536, 243706, 200406, 12742, 13966, 251165, 220372, 25973, 25990, 14135, 159009, 243062,
    235670, 202462, 55870, 64034, 89416, 332923, 64885, 188871, 200878, 100995, 160628, 127727,
    81191, 185490, 34374, 28899, 89504, 251535, 128039, 252987, 232412, 249462, 261410, 207116,
    247104, 155750, 35945, 83661, 251726, 91965, 134966, 261742, 92175, 121404, 103537, 243327,
    241577, 87234, 101206, 92243, 236894, 243209, 65594, 42429, 152781, 267440, 144981, 147816,
    100034, 15283, 92275, 13346, 185650, 226907, 115207, 115231, 101732, 200261, 80735, 247231,
    43442, 105358, 3717, 122966, 215987, 224895, 232739, 266824, 101744, 131431, 262702, 191964,
    67955, 215867, 84258, 93229, 262348, 42598, 106318, 258853, 105496, 165680, 177387, 39571,
    224217, 106416, 14802, 226493, 177034, 278617, 144564, 81581, 135339, 106823, 159287, 84408,
    14095, 93411, 129705, 203839, 160689, 4292, 293230, 247669, 32132, 32157, 186349, 15776,
    207735, 36528, 69519, 16028, 340301, 154563, 69671, 184315, 244255, 16087, 116285, 278778,
    139593, 343929, 107408, 116582, 16587, 26168, 116955, 259334, 44752, 329154, 285719, 251286,
    299765, 350174, 251361, 95254, 71253, 327205, 178821, 95279, 178885, 359339, 351905, 123677,
    242433, 280410, 298239, 157711, 338739, 54262, 210482, 124036, 128883, 204648, 145122, 131483,
    96258, 269095, 60820, 335047, 81900, 130715, 174685, 33055, 309295, 279493, 298747, 278259,
    223135, 260080, 134767, 224685, 354037, 304598, 237825, 281144, 327948, 144094, 358997,
    334173, 319105, 250084, 189817, 351482, 20574, 194562, 205421, 180430, 356534, 142140, 33394,
    342991, 97759, 255382, 318082, 99917, 274740, 237584, 272159, 108530, 126330, 219034, 47594,
    272217, 50121, 213505, 223348, 111440, 50138, 359842, 119488, 108949, 21639, 133463, 129247,
    278576, 248608, 21959, 126735, 256087, 40749, 200105, 126858, 200120, 279653]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, -4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [261381, 22297, 30941, 31055, 158858, 22369, 48246, 75605, 40804, 75494, 258502, 31077, 224032,
    89241, 64611, 63177, 91511, 75662, 54567, 55089, 33643, 120140, 103794, 91407, 50823, 279724,
    91843, 219676, 75512, 99536, 185080, 133625, 23352, 38605, 127003, 241999, 51666, 83731,
    215200, 55959, 171000, 23240, 91907, 219662, 213710, 10731, 57926, 248986, 261600, 9513,
    80754, 54059, 111138, 33678, 226227, 77287, 159159, 147468, 11821, 11943, 57190, 223676,
    192318, 181596, 36363, 15434, 24644, 83134, 83306, 164659, 10240, 27878, 219625, 170497,
    247046, 104473, 170376, 10043, 23403, 31689, 80629, 81098, 51394, 87007, 65775, 153315,
    183276, 175661, 85944, 29014, 235765, 258618, 203331, 109800, 114254, 262320, 53149, 128206,
    138425, 248972, 100404, 14579, 249487, 257624, 66922, 267641, 258837, 133786, 216093, 173902,
    4840, 111229, 148626, 148662, 259184, 317540, 294790, 154696, 59275, 345031, 35099, 250892,
    241410, 270985, 351778, 311304, 308211, 223143, 260108, 180595, 246389, 117375, 314389,
    356740, 142487]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, -8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [54774, 54784, 75605, 22369, 33555, 178, 75494, 22427, 34285, 55089, 22350, 63177, 50807, 91511,
    33643, 34746, 54567, 171000, 83134, 99536, 215107, 80281, 55219, 50823, 246965, 23820, 209123,
    235952, 55959, 10240, 23240, 1413, 234863, 251590, 75512, 103794, 27695, 80244, 33678, 9600,
    160926, 80754, 27878, 113793, 155807, 77287, 147109, 11943, 248986, 36363, 267594, 103433,
    219518, 28360, 30139, 55741, 219625, 10443, 104473, 219662, 137652, 1745, 155218, 11567,
    128009, 143123, 196612, 175661, 197933, 191838, 220096, 185309, 183617, 215547, 203331,
    109800, 100404, 3704, 37412, 262551, 66922, 267641, 258837, 2939, 191812, 339215, 5148,
    244234, 214477, 157170, 16974, 59269, 345031, 250892, 59640, 286132, 286194, 311304, 223143,
    208747, 314389, 246784, 336139]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, -8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [29813, 22350, 22369, 109531, 31047, 50807, 27695, 75696, 64611, 219432, 34285, 55089, 22427,
    34746, 215107, 120140, 234863, 23554, 251590, 155147, 80279, 76089, 50823, 23820, 33865,
    235952, 55219, 80754, 23240, 196947, 28399, 91843, 23485, 80815, 215200, 56606, 100324,
    127003, 103433, 219518, 224026, 215042, 28360, 160926, 22880, 55741, 27878, 164710, 173072,
    35696, 155807, 226227, 175661, 206358, 296887, 105457, 94214, 173580, 115343, 135378, 242858,
    83306, 103905, 215140, 219625, 10443, 48376, 104473, 137652, 1745, 89482, 155218, 262140,
    128009, 57685, 247098, 131732, 152759, 11625, 65826, 197933, 92186, 50439, 220096, 215547,
    130360, 121206, 241630, 105134, 135021, 163521, 14579, 81446, 248986, 3704, 267594, 253397,
    37412, 262551, 138250, 66922, 68022, 267641, 152183, 2939, 133786, 166442, 90312, 279846,
    32126, 67494, 191812, 4326, 235178, 111229, 339215, 5148, 167052, 271403, 52234, 161403,
    16974, 81729, 345031, 271580, 59640, 328447, 128844, 342523, 286132, 73042, 352592, 286194,
    223143, 97344, 231099, 75173]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, -8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [261377, 31055, 158862, 109531, 37843, 50807, 40804, 224034, 31077, 75494, 119870, 64611, 75696,
    53925, 89241, 219432, 55089, 215107, 75512, 155147, 50823, 38605, 219676, 234863, 23554,
    80279, 185080, 23707, 33865, 127003, 83134, 127034, 50902, 241999, 31202, 111898, 219530,
    213710, 75662, 196947, 85334, 215042, 83200, 160926, 134156, 33678, 215200, 57926, 195379,
    261600, 28131, 54059, 247046, 32198, 28189, 109662, 155807, 226227, 173797, 109855, 248972,
    223676, 14579, 15434, 48318, 9600, 206990, 83306, 164659, 136966, 55959, 170376, 111138,
    65775, 83772, 57726, 247098, 120653, 303264, 101033, 92186, 85944, 50439, 29014, 235765,
    130360, 316382, 236003, 241630, 135021, 163521, 192318, 81446, 36061, 253397, 257624, 68022,
    258837, 171404, 24644, 78464, 253299, 89811, 266116, 90312, 111229, 313852, 167052, 148662,
    271403, 317540, 52234, 359422, 262422, 348568, 217065, 336983, 250892, 271580, 71991, 344549,
    270985, 351778, 73042, 286209, 305626, 223143, 274232, 208747, 344658, 252218, 117375, 314389,
    50111, 142487]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, -8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c12c0 : List Nat :=
  [52905, 49465, 126976, 22313, 50807, 109531, 155147, 40869, 127003, 224034, 9332, 31055, 37649,
    260, 235659, 219432, 29871, 85303, 164248, 83161, 50902, 27601, 55334, 34203, 28101, 27628,
    85352, 219419, 76089, 225682, 203213, 261600, 215107, 261766, 131590, 23554, 185056, 85334,
    31202, 111863, 226043, 64611, 63439, 154019, 164388, 278685, 134916, 38566, 91835, 112117,
    64478, 120005, 50894, 103905, 30149, 76839, 41334, 265262, 232004, 211008, 63504, 154033,
    83229, 275260, 31265, 271085, 77173, 56148, 215140, 31448, 703, 173072, 22979, 309318, 215042,
    49572, 23278, 88679, 236077, 111986, 30322, 83200, 86334, 35829, 109691, 154062, 131629,
    237909, 143085, 196947, 127418, 104487, 232158, 184857, 83602, 219490, 41091, 22880, 265755,
    35696, 109662, 83310, 120734, 41104, 251606, 114341, 152016, 104496, 28767, 890, 753, 127613,
    183606, 121519, 121965, 235678, 82361, 282541, 82573, 120814, 109855, 56623, 25372, 210033,
    100324, 156330, 190353, 101100, 23375, 64490, 164710, 64166, 160550, 271274, 238029, 306101,
    161612, 224849, 183070, 127765, 83661, 261295, 137689, 43123, 221558, 42158, 267525, 92186,
    295140, 33755, 252343, 236003, 201642, 191636, 121206, 35976, 236890, 222291, 289265, 78464,
    115343, 52051, 303810, 122482, 221493, 67198, 211832, 100801, 164659, 28399, 144863, 155807,
    113841, 81113, 37357, 226269, 92618, 102820, 326510, 262140, 128020, 56777, 66534, 35945,
    78119, 3431, 162683, 92175, 121404, 103537, 50439, 188797, 86086, 114412, 247461, 195328,
    130360, 101206, 285192, 166241, 243209, 56662, 241630, 66051, 135021, 33982, 14400, 66783,
    197014, 4438, 198225, 243568, 101732, 138143, 14579, 131414, 148005, 215987, 226612, 87532,
    13470, 148022, 91102, 171352, 216061, 215890, 105496, 39571, 301681, 89811, 219891, 166440,
    200414, 110275, 77647, 38085, 156619, 222049, 307517, 114806, 270315, 170892, 12828, 67293,
    134683, 67301, 189952, 13966, 251157, 174023, 84408, 99805, 191812, 160689, 105863, 135378,
    32132, 89416, 226227, 200878, 166047, 127727, 34374, 251535, 173736, 128039, 120914, 232412,
    131732, 41650, 176494, 101033, 92151, 261742, 51780, 247427, 57075, 92243, 90108, 144964,
    211057, 39345, 136247, 191885, 267440, 92279, 222399, 147842, 226889, 13346, 163521, 57302,
    122929, 237120, 261911, 186026, 231762, 196237, 226907, 281799, 58278, 105341, 138551, 113870,
    202616, 122966, 262579, 253038, 207457, 101771, 131429, 115253, 253397, 198287, 216016, 48765,
    57452, 132430, 3851, 138250, 67955, 215867, 68022, 84258, 262348, 106318, 48790, 42633,
    165680, 37461, 289294, 130002, 253299, 224217, 253425, 226493, 136310, 266116, 90312, 263420,
    36443, 183648, 94014, 225925, 270336, 341879, 172740, 171688, 12856, 118426, 191797, 93409,
    67494, 14096, 25008, 203839, 207368, 129720, 186349, 285470, 103041, 236927, 111229, 192655,
    184315, 54489, 261004, 322100, 192749, 116193, 276633, 139595, 148935, 107408, 281824, 116582,
    178272, 178313, 278092, 278133, 202818, 116830, 44519, 149311, 269999, 163775, 149534, 123348,
    352116, 186866, 70954, 251286, 244773, 337005, 210339, 95199, 186902, 259405, 251361, 271580,
    327205, 178821, 95330, 178885, 247990, 351905, 149678, 289453, 132759, 270613, 242433, 210482,
    128844, 167929, 259553, 7232, 71991, 26467, 131483, 154825, 172108, 283428, 343242, 273706,
    272698, 256676, 264288, 72385, 158319, 46313, 270985, 360228, 81900, 73042, 130715, 287140,
    352592, 354530, 310225, 332504, 286194, 218013, 312810, 199114, 309291, 46600, 278259, 278287,
    144192, 278309]
private theorem eq12c0 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -4, 1) (1, 0, 1)
  c12c0 = m12c0 := by decide +kernel
private noncomputable def c12c450 : List Nat :=
  [224681, 336343, 269299, 336603, 292493, 19978, 284110, 180073, 343486, 153099, 224736, 73768,
    269424, 358997, 304715, 129045, 318401, 265687, 237845, 20688, 321247, 188262, 142140, 328568,
    108244, 110837, 255382, 20842, 201188, 252253, 108524, 237584, 272159, 278335, 50111, 74515,
    209955, 172504, 278366, 219034, 278380, 357159, 332536, 213533, 255596, 274405, 329702,
    108951, 21639, 307229, 278389, 213607, 276098, 322785, 80059, 265919, 52472, 231375, 113584,
    276140, 272230, 360616, 75173, 21959, 339714, 22078, 246879, 176279, 293137, 314494]
private theorem eq12c450 : m12c0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -4, 1) (1, 0, 1)
  c12c450 = m12 := by decide +kernel
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -4, 1) (1, 0, 1) (c12c0
  ++ c12c450) = m12 := (fastChain eq12c0 eq12c450)
private noncomputable def c13 : List Nat :=
  [43, 75379, 261377, 27593, 89, 29847, 397, 158862, 53970, 214879, 85428, 53925, 75696, 222159,
    30992, 258492, 100339, 75494, 86771, 214889, 314, 185080, 40804, 127152, 55346, 75512, 127034,
    98436, 64081, 113830, 83535, 127106, 119825, 75634, 146662, 89137, 197392, 229963, 667, 33678,
    33865, 49543, 109598, 11114, 85912, 221452, 82060, 48318, 75859, 224024, 256233, 109622,
    136966, 55784, 134156, 1096, 219578, 32198, 37291, 203623, 247098, 176466, 53330, 195379,
    55959, 104975, 1035, 55607, 241185, 10854, 55870, 164737, 42079, 65775, 120669, 303264,
    272899, 101583, 129985, 269948, 57926, 39389, 248972, 4478, 192318, 143368, 80735, 105399,
    135283, 278602, 136199, 24256, 104388, 160926, 112246, 28131, 50283, 75830, 222235, 120621,
    38763, 23707, 88941, 37628, 165175, 196192, 34359, 65123, 188871, 161060, 100995, 30219,
    252987, 249462, 120653, 251726, 146601, 29014, 65429, 261871, 260761, 37990, 87234, 316382,
    243158, 104757, 152781, 144981, 267538, 122175, 185650, 147893, 235057, 232720, 128316,
    147947, 32383, 58826, 36041, 36061, 253411, 177387, 4057, 128536, 24708, 263486, 258585,
    201422, 203713, 313852, 262422, 259334, 44752, 285719, 350174, 160869, 88612, 278192, 124036,
    145122, 204874, 269095, 351778, 179637, 274232, 250084, 189817, 231099, 344658, 252218,
    223512, 255574, 50138]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, -8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [43, 29813, 27593, 22350, 89, 27472, 397, 9172, 48196, 54937, 109572, 48267, 380, 27538, 75696,
    246959, 30992, 119825, 100339, 314625, 34285, 214909, 214889, 48304, 111085, 144830, 119870,
    258492, 146662, 64107, 222159, 27695, 119707, 50819, 80279, 235952, 89137, 229963, 31424,
    160926, 33865, 100722, 75859, 232372, 153551, 242955, 104539, 219576, 243038, 338663, 146805,
    260748, 224026, 55741, 1035, 120621, 11114, 76370, 250458, 196747, 55607, 243062, 222235,
    241185, 136911, 160500, 41257, 109976, 32198, 77233, 65123, 247098, 260761, 260821, 185341,
    269948, 102229, 4478, 147947, 93188, 110191, 173580, 103433, 51651, 24256, 50283, 63960,
    202462, 55870, 164737, 1628, 56178, 102591, 165175, 155218, 188871, 100995, 81191, 188903,
    261410, 120653, 176466, 65826, 272976, 129985, 57165, 152781, 144981, 122199, 93700, 115231,
    98941, 232720, 4496, 80735, 3704, 36041, 101744, 165569, 37412, 262702, 267641, 163637,
    152183, 258855, 147653, 153816, 128536, 279846, 81581, 159287, 293230, 207735, 69519, 339215,
    16028, 340301, 16087, 271403, 116285, 161403, 26168, 107729, 345042, 285719, 350174, 71253,
    123677, 328107, 342523, 124036, 278796, 269190, 179650, 174685, 8251, 145686, 276041, 189817,
    231099, 180430, 33394, 97759, 213432, 74438, 302337, 307113, 281327, 74599, 278576, 126721,
    40749, 279653]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, -8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [54774, 75379, 40268, 127272, 27538, 172802, 48196, 98421, 380, 9172, 214879, 113762, 221452,
    38343, 64348, 169970, 48304, 64284, 100339, 9423, 164532, 34285, 111085, 102407, 27695,
    232511, 98597, 35841, 89137, 113830, 235952, 242955, 222030, 203614, 338663, 146849, 50331,
    31221, 160926, 171007, 10478, 85912, 41281, 127570, 91872, 80279, 24258, 104388, 321721,
    49895, 27878, 23460, 41257, 219576, 109976, 203623, 185267, 184208, 28655, 261435, 1012,
    51651, 164688, 112246, 127404, 1679, 55741, 100824, 222235, 183524, 23377, 38763, 2167,
    332923, 65775, 247098, 191868, 40390, 109788, 122000, 42429, 176841, 159430, 118202, 58360,
    58392, 177097, 247626, 159327, 91659, 89535, 243062, 41370, 50283, 63783, 63960, 82350,
    160500, 23485, 23707, 219657, 164648, 28793, 165155, 196253, 77233, 34359, 65123, 155218,
    146926, 54074, 293947, 256897, 327390, 92709, 98562, 90046, 144273, 53330, 65826, 320093,
    65429, 151976, 260761, 225112, 30453, 129628, 112409, 12008, 12506, 48712, 144981, 222366,
    156182, 235023, 237313, 43320, 93700, 260778, 191360, 4496, 247231, 135235, 176929, 138560,
    166478, 39063, 66316, 123148, 29303, 24802, 123204, 166568, 28675, 288987, 176692, 166622,
    105837, 100082, 135361, 4847, 293230, 128668, 4937, 119320, 154664, 275978, 300856, 160060,
    107729, 304214, 350174, 178919, 123677, 134424, 45746, 256735, 269190, 271987, 179637, 274089,
    8102, 125614, 141463, 335880, 19839, 335928, 303576, 61974, 276041, 231099, 218814, 180430,
    223291, 328501, 97759, 277800, 111492, 176217, 304911]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [75383, 27, 29813, 261377, 27593, 89, 158862, 397, 9172, 27538, 111940, 22704, 113791, 214879,
    127272, 22415, 127152, 40804, 38343, 258492, 185080, 176324, 50857, 34285, 30989, 53925,
    30992, 127034, 83147, 53974, 380, 153551, 134206, 102407, 119825, 667, 31424, 243045, 64081,
    89137, 113830, 252455, 27923, 98436, 87112, 50331, 221452, 136199, 83363, 91872, 314, 158946,
    224024, 164688, 321721, 28145, 171007, 203623, 53960, 56497, 260778, 105635, 104388, 104975,
    134156, 120621, 82350, 1096, 41257, 219657, 34359, 65775, 30219, 188903, 120653, 251726,
    66115, 80735, 135235, 226604, 138560, 147653, 185382, 68822, 48318, 91659, 50934, 28131,
    28431, 164737, 2167, 196253, 196192, 321454, 11543, 327390, 236624, 90046, 120669, 53330,
    82407, 65826, 320093, 261871, 151976, 40390, 235765, 189117, 57336, 98941, 128316, 32383,
    36061, 58360, 98979, 148134, 78447, 192001, 128536, 115369, 265416, 24708, 279846, 278594,
    166478, 39063, 41928, 156390, 66316, 123148, 24802, 166568, 42937, 201422, 77825, 203713,
    4847, 247234, 313852, 154664, 182152, 273260, 212256, 154680, 262422, 160060, 107729, 310942,
    71339, 88612, 178944, 124036, 145122, 275482, 45746, 157847, 152384, 274089, 125614, 125619,
    275599, 248405, 335928, 303576, 218814, 292751, 110862, 277800, 316113, 358282, 109272]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [75379, 261381, 22297, 27593, 126976, 49465, 89, 40804, 155147, 48246, 40869, 31055, 75512,
    75494, 397, 219432, 127003, 222159, 111940, 158862, 109531, 50807, 221452, 258492, 224034,
    75760, 214879, 314, 83147, 54567, 63344, 119825, 113791, 127034, 127152, 28101, 53974, 27923,
    55334, 30992, 164248, 30989, 53925, 127106, 80279, 75989, 98436, 50902, 215107, 176324, 38343,
    85303, 75696, 154019, 131590, 275279, 99572, 87112, 41177, 211008, 236544, 11114, 134206,
    86771, 83229, 185080, 129953, 33615, 146662, 83248, 64081, 35696, 41162, 265262, 158946, 667,
    224024, 109622, 38566, 30061, 76077, 89137, 34808, 120005, 109598, 34457, 136966, 241185,
    30179, 32198, 131629, 237909, 275260, 278685, 111863, 50894, 76116, 236077, 243045, 41334,
    181333, 203623, 91872, 75634, 48318, 56148, 103907, 251604, 55784, 152016, 236598, 173072,
    41091, 83310, 134582, 136199, 100801, 120734, 321713, 22880, 134156, 1096, 55870, 170376, 890,
    37291, 53960, 303394, 295140, 56480, 164659, 28131, 104487, 235678, 104546, 164737, 23707,
    111986, 82130, 279288, 226227, 196192, 89729, 207091, 248934, 65775, 236858, 83661, 101583,
    53330, 43123, 50439, 83699, 56497, 121206, 260778, 57336, 66115, 57376, 49996, 78464, 195379,
    152234, 190357, 189952, 86334, 31796, 41104, 50934, 203220, 24292, 49895, 98590, 23375,
    120621, 38605, 83363, 271274, 155807, 282541, 77287, 42079, 166047, 54074, 30219, 53308,
    56777, 252987, 166712, 120653, 120669, 303264, 261295, 82407, 92186, 29014, 261871, 57075,
    130360, 37990, 87234, 57165, 258571, 231202, 57926, 3585, 89789, 223676, 128316, 143368,
    14579, 32383, 36061, 226604, 98979, 159273, 278728, 166440, 24708, 278594, 166478, 221489,
    185382, 192025, 192062, 68822, 77825, 203839, 91659, 89535, 28431, 64166, 88941, 10078, 80823,
    65060, 164808, 77233, 184638, 82542, 1734, 102820, 11543, 100995, 236624, 232412, 90046,
    249462, 101033, 251726, 261742, 85944, 151976, 99733, 86086, 181516, 33755, 183606, 232022,
    235765, 236003, 25372, 241630, 90108, 138046, 211057, 135021, 58018, 222380, 293618, 222399,
    58073, 122167, 226889, 163521, 13374, 33982, 176886, 207450, 88502, 4438, 43355, 98941,
    232720, 222441, 106112, 80735, 209307, 261491, 144028, 4563, 57347, 113870, 15434, 135283,
    24644, 253299, 224217, 128536, 119272, 177034, 265416, 266116, 67138, 41928, 307517, 123148,
    203448, 29287, 341879, 67293, 42937, 175831, 123267, 29394, 201422, 350767, 224899, 135361,
    203713, 289301, 128675, 32157, 247234, 267701, 139236, 100114, 107092, 267022, 236927, 313852,
    363861, 198417, 49103, 107408, 70261, 222851, 154664, 178313, 278542, 182152, 273262, 212256,
    209512, 167435, 116830, 70444, 163775, 116959, 262422, 259334, 117022, 84664, 298151, 345042,
    254133, 285719, 86731, 241832, 95199, 238841, 362975, 310942, 270613, 6422, 242433, 145122,
    131483, 154825, 283428, 72196, 172168, 362346, 174598, 140784, 259765, 201845, 314992, 245408,
    150521, 234050, 158319, 270985, 204874, 273980, 338907, 230319, 351778, 81900, 73042, 326397,
    286266, 125614, 125619, 275599, 310312, 278931, 29614, 336603, 292493, 248405, 335928, 19978,
    8816, 20184, 350690, 270860, 265687, 292751, 362433, 203089, 142205, 180636, 74354, 252253,
    323290, 191536, 223512, 50138, 111461, 237163, 327286, 276098, 142612, 80059, 47841, 113584,
    278982, 358282, 354916, 109272]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [27, 80212, 37298, 27467, 30941, 50215, 29847, 40836, 31077, 48283, 22704, 83161, 83535, 34749,
    104200, 152978, 153106, 48376, 49543, 90945, 247046, 28767, 82060, 579, 1035, 54059, 35369,
    209123, 134092, 91835, 226429, 235663, 34780, 31265, 104922, 51666, 1678, 104975, 55607,
    75830, 37628, 33678, 64126, 31351, 103891, 272899, 243327, 189117, 248972, 36327, 147945,
    131414, 114942, 231234, 206413, 91482, 134916, 240887, 101427, 27868, 55734, 114341, 51315,
    64490, 31448, 828, 89608, 37357, 64885, 161060, 185475, 232676, 183070, 127765, 144272,
    152752, 120814, 121379, 120963, 103537, 2656, 65429, 121092, 129985, 129614, 12015, 36006,
    42422, 14456, 138527, 135235, 105399, 161795, 253350, 147699, 258585, 114806, 170830, 89041,
    123203, 171688, 274918, 107139, 139595, 237660, 227924, 160060, 59479, 186902, 327205, 196396,
    71339, 208443, 135459, 190751, 87943, 295704, 187351, 179637, 320253, 260108, 292395, 141463,
    239829, 344658, 252218, 205443]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, -8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [27467, 52905, 30941, 50215, 52524, 29847, 27601, 31077, 152978, 232004, 34202, 83161, 29871,
    104200, 22979, 83535, 27628, 237925, 164388, 35665, 252455, 225682, 54059, 247046, 196947,
    31265, 49543, 90945, 28767, 31351, 91835, 176466, 272899, 203213, 51666, 104975, 1035, 75830,
    37628, 33678, 224851, 183070, 127765, 210033, 248972, 14456, 36327, 147945, 131414, 263486,
    114942, 91482, 82060, 112246, 101427, 55959, 114341, 55607, 64490, 31448, 154062, 64885,
    161060, 185475, 120814, 146601, 65429, 51827, 121092, 129985, 201642, 138386, 152781, 39345,
    267538, 100034, 4478, 43442, 105399, 148005, 253411, 226493, 136310, 253350, 258585, 114806,
    171688, 118426, 206413, 160689, 139595, 178272, 251286, 210339, 186902, 250892, 327205,
    351905, 87945, 60956, 179637, 351201, 320253, 199425, 239829, 344658, 252218, 292788, 110862,
    142487, 21639, 313579, 265919]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, -8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [27, 37298, 52905, 169, 54895, 27601, 22415, 164265, 22704, 31077, 48283, 29871, 185056, 83161,
    225682, 102407, 252455, 50857, 153106, 31424, 247046, 99564, 196947, 154033, 214993, 100929,
    34749, 153551, 51691, 28767, 91835, 31265, 9657, 51666, 1678, 64490, 164710, 48376, 219657,
    64126, 89608, 34359, 103891, 272899, 51827, 210033, 189117, 248972, 192164, 131414, 39063,
    200974, 114942, 235663, 28399, 101392, 28145, 32175, 114341, 111131, 31448, 37357, 136653,
    34374, 241250, 183070, 131732, 152752, 120814, 120963, 103537, 320093, 2656, 121092, 56623,
    201642, 53148, 166241, 36006, 66783, 231762, 36327, 135235, 215817, 58360, 138560, 148005,
    226493, 161795, 136310, 232943, 156619, 156390, 29278, 114806, 123203, 129720, 107139, 237660,
    278099, 227621, 160060, 59479, 327205, 26467, 343242, 45746, 274089, 320253, 343486, 8922,
    304773, 205443, 110862, 357323]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [27, 37298, 52905, 27467, 30941, 50215, 169985, 9139, 82074, 40836, 54895, 209076, 22415, 31077,
    48283, 164265, 22704, 83535, 225682, 29871, 104200, 102407, 160906, 153106, 134092, 214993,
    153551, 90945, 579, 48376, 235663, 34749, 9657, 159316, 51666, 32175, 56004, 247046, 219657,
    828, 33678, 209123, 64126, 34359, 103891, 51827, 166241, 189117, 248972, 192164, 114942,
    30018, 51691, 240887, 1678, 28145, 114341, 64490, 111131, 89608, 37357, 12071, 232676, 163455,
    144272, 152752, 252708, 146601, 120963, 320093, 2656, 260754, 25308, 121445, 121092, 65545,
    201642, 36006, 42422, 36327, 215817, 148005, 28605, 161795, 136310, 232187, 147699, 211942,
    156390, 114806, 170830, 123203, 129720, 274918, 330913, 107139, 237660, 282922, 227924,
    160060, 196396, 87943, 26467, 146304, 205443, 292788, 110862, 357323]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [52905, 22313, 29813, 52744, 164248, 30944, 50709, 80336, 48196, 146, 219417, 85352, 50807,
    169970, 22624, 27695, 260, 9332, 119873, 232004, 91413, 235659, 251513, 31412, 9471, 34285,
    76089, 719, 53943, 235952, 246959, 9423, 88426, 226073, 185056, 131651, 22965, 232372, 224026,
    120005, 27726, 241979, 27982, 170038, 173120, 9931, 40989, 242955, 75859, 317393, 524, 63504,
    229963, 55292, 103905, 160926, 127548, 55741, 135060, 10458, 1177, 265749, 113830, 234863,
    215107, 100339, 164752, 134916, 64152, 112246, 164710, 64107, 31643, 159001, 31351, 64478,
    202434, 86334, 84058, 39150, 136911, 235670, 258513, 64647, 170193, 111085, 35650, 154003,
    251590, 127418, 117878, 145696, 326484, 753, 323358, 133975, 56200, 243062, 215140, 35829,
    215099, 35841, 154062, 50283, 76346, 23485, 219576, 224949, 222235, 104487, 240177, 109672,
    250417, 50966, 190038, 159327, 28360, 100824, 63960, 55989, 219921, 109976, 28767, 262530,
    23403, 237729, 50410, 33865, 203576, 48376, 55841, 55675, 85546, 91659, 320516, 170388, 10657,
    83310, 260731, 247070, 38763, 104496, 63930, 88679, 332923, 219753, 89482, 65123, 155218,
    226269, 65027, 165155, 159041, 113841, 48506, 37357, 82385, 207378, 34374, 92689, 2405,
    155569, 170609, 247098, 127765, 131909, 38168, 35945, 176494, 43165, 175661, 164913, 48526,
    293831, 121404, 138031, 222526, 196811, 279759, 260761, 153172, 222534, 235695, 153594,
    200201, 39295, 247461, 263314, 128149, 38830, 172892, 65564, 92243, 85956, 136716, 12430,
    243209, 65606, 64764, 165173, 165188, 155807, 90971, 98653, 117951, 326510, 130407, 127727,
    247312, 41443, 144147, 128039, 261410, 131732, 247104, 81223, 101524, 131841, 83661, 209188,
    11625, 43123, 65826, 197933, 196786, 11711, 40366, 13063, 42213, 261642, 145808, 215717,
    56972, 121086, 85609, 247427, 147476, 101206, 39326, 185341, 303841, 130043, 121206, 240865,
    12008, 236241, 183640, 165538, 248916, 101714, 4514, 192334, 184208, 99680, 58400, 13470,
    278694, 262551, 171352, 219834, 84258, 152183, 42598, 106310, 177097, 222063, 94010, 123148,
    123152, 248722, 270315, 29303, 146046, 341879, 28675, 114854, 172740, 68317, 52830, 154222,
    92603, 54074, 256897, 14204, 224849, 164949, 28955, 65942, 87421, 109788, 112145, 64978,
    320539, 104689, 77429, 136596, 104725, 35976, 25436, 102948, 105134, 267454, 144981, 185614,
    251068, 92279, 67680, 106060, 36280, 247552, 43320, 267483, 237134, 207450, 186026, 197014,
    4438, 226907, 3638, 135222, 243794, 226914, 192354, 3685, 58826, 267594, 131429, 37412,
    138600, 119198, 57452, 177512, 13564, 67935, 175775, 67955, 42554, 132471, 267641, 138626,
    215890, 37444, 105496, 156270, 220227, 156316, 106376, 173580, 192001, 156330, 115343, 122454,
    166442, 200414, 12742, 32061, 156617, 278004, 28638, 183648, 78648, 36462, 36469, 87654,
    183672, 67266, 67343, 221619, 51641, 93355, 86453, 86476, 252379, 166605, 160656, 106823,
    40554, 220359, 122841, 191812, 48928, 4326, 236561, 257595, 121049, 251769, 122017, 39359,
    191885, 330881, 122035, 112437, 305292, 29127, 163594, 130521, 258779, 13346, 186200, 230071,
    37694, 102229, 198229, 200255, 118208, 43442, 145956, 128363, 202616, 122966, 138197, 101771,
    52007, 197896, 41797, 132077, 173865, 262350, 68613, 243818, 129666, 209363, 52050, 39607,
    29240, 232187, 127678, 303810, 291025, 279846, 67171, 51608, 39629, 80983, 315160, 170892,
    28659, 171646, 81002, 123204, 170943, 271224, 42971, 177180, 263489, 166622, 67361, 58563,
    68446, 251103]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [39742, 105837, 305266, 128637, 93409, 100082, 90417, 160689, 315136, 303873, 58664, 247669,
    32132, 115016, 153152, 90110, 162760, 58073, 115093, 200238, 159451, 261911, 281799, 216146,
    51973, 247231, 177316, 113862, 257889, 42537, 121731, 112844, 276412, 301681, 4097, 66980,
    131457, 115369, 4124, 279868, 213809, 166431, 147423, 220270, 110275, 24123, 68204, 86368,
    132540, 190344, 118426, 53505, 284621, 67405, 220372, 101851, 318911, 356271, 349303, 15612,
    291082, 360120, 327574, 258116, 227074, 211464, 156819, 162591, 326590, 327584, 276540,
    296743, 113080, 106949, 69218, 349316, 69259, 115838, 222683, 297824, 279872, 181948, 235178,
    107029, 139236, 186325, 87755, 286935, 323413, 308681, 186349, 43924, 69408, 279900, 216320,
    272499, 251235, 15854, 94512, 350039, 318264, 339215, 244241, 279996, 204127, 271403, 116212,
    253713, 348226, 320407, 90610, 263698, 49780, 52234, 244378, 350509, 262390, 297946, 308696,
    280124, 273202, 263774, 174172, 174183, 167304, 253879, 312130, 167341, 233366, 280153,
    116582, 355527, 161403, 182109, 149049, 87892, 360557, 247689, 116720, 294100, 208157, 331026,
    291433, 301969, 280208, 280230, 247770, 5704, 182218, 5727, 211585, 5762, 16974, 5783, 162057,
    322248, 5875, 280256, 167775, 315464, 268070, 247845, 149534, 52294, 352116, 94971, 293663,
    271481, 326013, 193253, 212390, 178744, 59352, 70954, 293318, 129770, 251286, 123424, 244773,
    317656, 254219, 149662, 251323, 210339, 254268, 259405, 268187, 362470, 359953, 251361,
    291745, 267072, 211203, 327205, 193317, 178821, 95291, 44935, 186973, 354344, 208395, 273512,
    273523, 309544, 196653, 128792, 84748, 149681, 249817, 204498, 103695, 123677, 87945, 71491,
    328318, 140298, 280282, 328612, 287821, 336290, 123729, 233613, 256636, 280307, 279402,
    261053, 26373, 276836, 340216, 204631, 271693, 59895, 280346, 233727, 280357, 272262, 6893,
    317128, 45439, 348129, 270679, 155436, 271770, 265561, 228315, 280410, 230222, 182384, 157711,
    259514, 304974, 144037, 30640, 71867, 259553, 342523, 232225, 280528, 172060, 276989, 182419,
    204648, 7232, 317149, 259663, 326119, 340571, 71944, 280581, 154825, 150042, 88645, 343218,
    349533, 327805, 39833, 280614, 272713, 313762, 244991, 193839, 162194, 18109, 280649, 283496,
    217668, 280662, 45918, 140723, 79355, 284290, 168254, 172190, 280687, 72385, 179413, 358375,
    60633, 286132, 248278, 146553, 302168, 200544, 60820, 260038, 18936, 269204, 245661, 35178,
    8102, 130715, 330703, 168547, 280768, 286194, 53691, 280787, 61342, 160348, 254866, 311306,
    309291, 280822, 46600, 279493, 350269, 194216, 19308, 46647, 351172, 279535, 330057, 310251,
    26727, 316955, 8475, 155032, 245727, 334678, 46877, 317869, 292319, 125493, 260142, 73256,
    266547, 300036, 248342, 182630, 125593, 141463, 335880, 172971, 277381, 172358, 172377,
    189706, 269299, 19839, 313523, 281713, 280954, 47062, 267290, 40613, 280969, 245951, 125824,
    280977, 20022, 47107, 49244, 61528, 162509, 61582, 174913, 281049, 169177, 306898, 301406,
    284119, 335076, 34722, 97280, 176118, 169243, 281093, 260195, 281144, 180147, 260230, 269472,
    102049, 277686, 231341, 337928, 73989, 36919, 248480, 141989, 213292, 62266, 327843, 111766,
    199429, 235399, 231099, 281200, 276073, 265687, 345716, 99452, 180430, 97671, 180509, 344180,
    310702, 97684, 108232, 213387, 239879, 110837, 194654, 97759, 310391, 266721, 182817, 237040,
    20892, 205487, 108435, 126261, 199594, 62555, 281237, 272163, 281248, 133259, 151297, 218964,
    194684, 261225, 301885, 246418, 126330, 281327, 172480, 74599, 327877, 278366]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -2, -1) (1, 0,
  1) c22c450 = m22c450 := by decide +kernel
private noncomputable def c22c900 : List Nat :=
  [308484, 113498, 30821, 151512, 88826, 206781, 175197, 40204, 246633, 188346, 118828, 196090,
    327893, 299306, 175209, 281379, 333691, 176199, 265919, 52472, 209937, 200752, 255860, 111492,
    334286, 353671, 200010, 241961, 142731, 296366, 80089, 191230, 176217, 172647, 109165, 52491,
    169748, 205587, 201270, 176238, 360616, 27328, 103724, 201286, 126761, 353281, 49834, 129853,
    339714, 224825, 333668, 98258, 137129, 229901, 133598, 256142, 279653, 98320, 346648, 328536,
    176279, 102177, 310525, 281475, 175398, 221430]
private theorem eq22c900 : m22c450 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -2, -1) (1, 0,
  1) c22c900 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -2, -1) (1, 0, 1)
  ((c22c0 ++ c22c450) ++ c22c900) = m22 := (fastChain (fastChain eq22c0 eq22c450) eq22c900)
private noncomputable def c23 : List Nat :=
  [43, 54774, 40274, 82018, 54784, 22350, 37837, 27593, 22369, 22427, 85303, 83161, 129949,
    100655, 246899, 178, 397, 80281, 40956, 37649, 27628, 127062, 54956, 63177, 34746, 104096,
    48267, 27552, 91511, 63278, 144830, 214909, 54937, 158874, 232092, 22737, 109572, 113820,
    160461, 246917, 119825, 35297, 55219, 163285, 242879, 35592, 119707, 104239, 91835, 40789,
    54368, 537, 38353, 50823, 38407, 9575, 200183, 40292, 34836, 318459, 478, 309318, 55561,
    80244, 246965, 209123, 214095, 33643, 103433, 219518, 23441, 86701, 31265, 80754, 31448,
    76387, 155481, 914, 48330, 120256, 10498, 33629, 188681, 188688, 33696, 118008, 1552, 23820,
    82379, 234895, 309620, 82313, 101100, 1035, 23050, 10199, 76040, 64637, 64185, 250452, 197431,
    234868, 243078, 160492, 31303, 23352, 1413, 104424, 10443, 215547, 11045, 50934, 32174, 37903,
    55607, 37605, 1061, 10854, 1628, 55902, 10043, 10078, 56178, 272976, 131192, 184229, 129985,
    207145, 56623, 39335, 260876, 53403, 241220, 153339, 200261, 131414, 224390, 106763, 200883,
    104922, 36112, 127349, 22880, 30139, 89330, 27878, 38498, 202554, 243016, 87095, 202462,
    76370, 170362, 37594, 64034, 102591, 160950, 77992, 117962, 11567, 2396, 56310, 56777, 41660,
    170676, 155197, 102627, 31884, 25261, 11205, 241577, 65429, 260809, 220096, 57088, 183617,
    121950, 49682, 185553, 76983, 128160, 243178, 65594, 267538, 159430, 103580, 135188, 186229,
    3631, 186045, 243568, 101732, 13418, 237952, 93746, 248986, 122297, 148005, 93188, 222464,
    307499, 66922, 68884, 78772, 39719, 185813, 84408, 190178, 166669, 251178, 4292, 25973, 25990,
    10174, 64490, 219625, 89561, 56681, 144863, 89416, 23264, 81079, 243219, 243247, 34338,
    137652, 243130, 188871, 185475, 78037, 160628, 12132, 81191, 38796, 146581, 131799, 308651,
    120930, 183070, 155750, 120814, 82409, 249077, 91968, 2041, 82417, 56835, 162683, 51424,
    191838, 51232, 241278, 134186, 53109, 92809, 285192, 56662, 284519, 152781, 319150, 122915,
    176542, 66741, 345595, 36291, 115231, 232720, 14469, 105341, 138143, 222449, 3653, 147947,
    210202, 36041, 231800, 195457, 295099, 32402, 54126, 152157, 3813, 261928, 43497, 106227,
    105457, 166819, 243638, 154347, 102264, 200373, 57492, 2939, 165680, 253079, 87316, 251157,
    198081, 104042, 14095, 99805, 43745, 165111, 48971, 53523, 14135, 37485, 113071, 52186, 15776,
    207735, 161970, 350020, 69519, 237382, 171742, 5148, 16028, 340301, 69671, 244234, 237413,
    184315, 244261, 16067, 16087, 69934, 279676, 157146, 157170, 190523, 116905, 116955, 139917,
    113296, 44752, 256537, 59245, 59254, 190625, 345031, 182257, 32895, 329154, 340516, 289348,
    29484, 299765, 251354, 268195, 71253, 204472, 95279, 59640, 244857, 178885, 269095, 280713,
    360430, 250016, 240663, 335047, 260058, 73042, 179637, 194126, 174685, 19089, 277257, 336384,
    125236, 278259, 277555, 26988, 245996, 331281, 218554, 282732, 73768, 277616, 324017, 300168,
    231323, 144094, 304713, 327831, 246245, 351482, 326975, 274322, 33394, 255382, 62502, 246373,
    169437, 74438, 209955, 133289, 47594, 272217, 274454, 21959, 126735, 151837, 117644, 246822,
    200105, 62919, 126858, 85254, 113730, 63064]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, -4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [75605, 33555, 27472, 34797, 117, 83134, 136153, 9288, 86771, 52, 164300, 258492, 99536, 54567,
    9407, 22509, 55089, 255, 242821, 55027, 89137, 34202, 130387, 235645, 29958, 49588, 242981,
    41101, 251606, 23240, 88941, 56606, 130031, 101427, 91903, 55870, 146839, 265293, 270958,
    58441, 164328, 24286, 51706, 27740, 104975, 113793, 75830, 120406, 104473, 77233, 271107,
    250302, 92214, 65458, 206358, 25372, 137400, 103376, 82122, 76551, 51117, 23831, 55755, 28405,
    40462, 241199, 127986, 11114, 23680, 219662, 146805, 64769, 117900, 1745, 41492, 51394,
    243284, 207191, 100381, 83788, 303394, 343851, 196612, 143188, 120843, 134966, 2649, 130454,
    48691, 37990, 260821, 38850, 11943, 166293, 57966, 249309, 13342, 132410, 235057, 145943,
    104021, 43398, 209299, 105399, 58838, 175731, 51526, 48581, 42612, 68642, 106325, 77788,
    32157, 103041, 297860, 154563, 52885, 59269, 345042, 189428, 329257, 273554, 141164, 348855,
    277635, 319073, 188029, 203519, 189817, 237842, 282425, 310415, 314389, 74449, 175088, 246784,
    256074, 256087, 274469, 169923, 142993]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, -8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [35277, 75605, 33555, 27472, 83120, 104138, 98415, 34755, 99536, 22809, 52, 258492, 76318, 9598,
    54567, 9288, 22509, 380, 242821, 55027, 137217, 55365, 200155, 1452, 27902, 130387, 164328,
    23240, 51145, 88941, 146839, 31654, 270958, 58441, 29958, 82122, 77937, 28399, 27740, 23591,
    113793, 75826, 91903, 34297, 1466, 104473, 82229, 10084, 114192, 311118, 131153, 207226,
    50373, 92214, 65458, 99733, 56574, 206358, 92357, 260881, 114993, 135381, 55755, 120406,
    247044, 23680, 219662, 64769, 11482, 51394, 247292, 243290, 155739, 303394, 176783, 120818,
    155591, 48691, 37990, 11930, 11943, 102669, 135110, 249309, 135025, 66067, 13342, 222425,
    155925, 235057, 145943, 84201, 52583, 104021, 92342, 57407, 58838, 175731, 165569, 253397,
    2902, 226478, 51526, 138938, 68628, 115573, 129705, 147759, 163176, 190388, 111226, 107277,
    285687, 244677, 359888, 208338, 268232, 269186, 141164, 224146, 9018, 319073, 20513, 282425,
    310415, 74449, 142993]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, -8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [257010, 35277, 75605, 33555, 9172, 22565, 29871, 104138, 27472, 98415, 136153, 34755, 52,
    99536, 380, 200155, 55027, 86825, 137217, 83202, 1452, 196601, 146823, 131372, 31654, 242821,
    215042, 130387, 82122, 64284, 232158, 82229, 92357, 270958, 50736, 103444, 28399, 23240,
    113793, 91903, 120406, 34297, 1466, 80815, 10084, 338663, 271107, 145860, 137473, 50373,
    56574, 145943, 260881, 51651, 77937, 252667, 55749, 28405, 101117, 213734, 196253, 11482,
    98808, 247292, 243290, 327390, 258110, 207226, 120818, 65911, 130454, 155591, 265377, 65458,
    99733, 48691, 11930, 11945, 11395, 102669, 135110, 66067, 84201, 104021, 4583, 58838, 43832,
    165569, 253397, 58441, 51526, 14125, 114993, 14184, 163176, 190388, 269999, 271580, 349659,
    269190, 141164, 277174, 224146, 9018, 20513, 282425, 47499, 274469, 22082, 142993]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, -8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [29871, 27472, 104138, 34797, 117, 164300, 380, 155147, 9407, 64611, 219432, 34203, 136153,
    258492, 255, 242821, 55027, 88941, 196601, 89137, 127613, 200155, 215042, 1452, 130387, 23554,
    219456, 29958, 56606, 64284, 91903, 120406, 104473, 80815, 265293, 92214, 132292, 58441,
    103444, 24286, 28399, 101427, 51117, 23240, 55870, 11114, 338663, 146839, 77233, 271107,
    145860, 83788, 206358, 25372, 137400, 92357, 270958, 87532, 76551, 77937, 252667, 55749,
    28405, 127986, 55811, 232158, 23680, 146805, 64769, 11425, 65060, 41492, 243290, 211983,
    100381, 137357, 303394, 343851, 102876, 92175, 130454, 51780, 236868, 31915, 99733, 37990,
    105056, 260821, 38850, 11930, 11943, 165513, 210033, 50642, 13342, 104021, 92342, 105399,
    175731, 165569, 260881, 253397, 2902, 51526, 48581, 138938, 42612, 106325, 43872, 14125,
    103041, 285687, 269999, 52885, 345042, 190677, 329257, 208338, 271580, 273554, 283307, 269186,
    96522, 352592, 234380, 276041, 189817, 237552, 282425, 274469, 142993, 29803]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, -8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [43, 54774, 257010, 35277, 54784, 52, 82018, 22350, 22369, 127272, 178, 27593, 100777, 246903,
    235928, 104138, 40956, 48267, 29871, 100666, 242821, 27552, 34755, 54368, 27628, 9288, 91511,
    34746, 37649, 98415, 54937, 104096, 200155, 54956, 109572, 113820, 119961, 22737, 55027, 380,
    214909, 232092, 55219, 160461, 247002, 86825, 119707, 104239, 31246, 38353, 50823, 83202,
    35592, 40292, 55446, 120458, 9840, 131675, 130387, 80244, 34836, 100758, 137217, 247020,
    10498, 103433, 219500, 219518, 246965, 120256, 131372, 34527, 197431, 31654, 33629, 33643,
    23820, 27878, 10443, 1452, 80815, 76387, 250452, 214095, 50934, 219625, 64177, 82379, 83344,
    146805, 31477, 86701, 80559, 1035, 89330, 155276, 1413, 76040, 10047, 64034, 155310, 243091,
    11045, 82313, 252667, 23352, 101117, 1061, 34297, 170499, 188681, 76838, 82229, 114151, 56178,
    102669, 243572, 77937, 28399, 113793, 23050, 104424, 1466, 87095, 10084, 144692, 131153,
    25261, 11205, 99733, 215547, 56574, 52808, 24048, 262321, 128160, 29088, 32334, 145943,
    200269, 92357, 270958, 144540, 295099, 54160, 32174, 101100, 37903, 30139, 55607, 202462,
    188688, 89416, 238007, 32219, 147200, 78037, 256244, 146581, 2396, 207214, 258110, 207226,
    221558, 236738, 82417, 56835, 51424, 191838, 154295, 65429, 247397, 50373, 92809, 220096,
    121950, 49682, 185553, 207145, 76983, 243359, 267538, 103580, 132371, 135188, 115231, 4496,
    101732, 13418, 3653, 198256, 51507, 93750, 105442, 57407, 171325, 260881, 3813, 43497, 2902,
    58441, 58452, 307499, 243638, 210704, 166863, 102264, 138938, 15054, 135339, 185813, 24965,
    195541, 14095, 114993, 25973, 105896, 98597, 76370, 37594, 1628, 23264, 80604, 213734, 215609,
    102591, 156036, 243229, 243233, 215226, 11482, 98808, 247292, 185475, 12132, 81191, 243290,
    38796, 327390, 56310, 128020, 57685, 146951, 240327, 87394, 82409, 120818, 155197, 51232,
    155591, 65458, 48691, 57088, 183617, 340158, 270294, 11395, 284519, 135110, 319150, 240845,
    122923, 66067, 307540, 77033, 345595, 176568, 147935, 84201, 104021, 154316, 295152, 232720,
    14469, 186061, 92342, 222446, 138143, 222449, 147947, 113882, 148005, 58838, 232739, 231800,
    195457, 119180, 83891, 152157, 106227, 67857, 105457, 226478, 51526, 295168, 335499, 200373,
    303863, 104042, 114964, 99805, 216137, 15575, 243749, 25035, 113071, 14184, 84422, 52184,
    163176, 15776, 244111, 190388, 282544, 36560, 111226, 69519, 237382, 329214, 69671, 244234,
    167075, 244261, 16067, 16087, 190523, 244579, 116905, 160059, 44752, 103132, 59254, 190625,
    59269, 345031, 59297, 217073, 182310, 17389, 299765, 268195, 71253, 342196, 59640, 251389,
    268315, 209633, 281841, 332108, 193631, 269095, 349659, 179514, 280713, 60859, 141164, 260058,
    245701, 298677, 224146, 199075, 179695, 97220, 8876, 237529, 9018, 126088, 324017, 300168,
    231323, 144094, 319073, 304713, 97541, 110798, 239713, 327983, 351482, 20513, 311373, 325450,
    191177, 188210, 329664, 218816, 246316, 97646, 328114, 274368, 250150, 108523, 74438, 47594,
    21959, 126721, 195179, 151837, 117644, 246822, 62919, 246842, 260687, 22082, 142993]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, -4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [246890, 40274, 75605, 129949, 33555, 119949, 22809, 22861, 80281, 99536, 37844, 35297, 397,
    76318, 478, 163285, 242879, 54567, 55806, 10078, 129985, 164328, 23004, 309318, 75826, 38498,
    146839, 23441, 37343, 22565, 30034, 63214, 29958, 200883, 22880, 24292, 51145, 91903, 237876,
    33696, 311118, 131192, 243178, 14220, 191345, 249309, 131414, 243078, 104975, 10174, 23672,
    202554, 55881, 219662, 234895, 91835, 98768, 117962, 120930, 53109, 243328, 241577, 161583,
    285192, 144963, 155925, 24588, 52583, 153339, 248986, 93188, 13504, 222464, 165914, 115573,
    78772, 166669, 43745, 259353, 244857, 178885, 268232, 254768, 250016, 179637, 194126, 26988,
    326975, 328961, 74449, 113475, 339709, 311010, 118835, 113730]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, -8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [22261, 40274, 80193, 222130, 75605, 54867, 50909, 104147, 22809, 50768, 22861, 80281, 9172,
    129949, 38371, 63118, 215066, 35297, 99536, 37844, 127325, 30012, 55806, 192184, 22565, 30034,
    63214, 129447, 24292, 75826, 55881, 10078, 120286, 37329, 42307, 249309, 54567, 104940,
    104951, 23672, 127704, 33696, 311118, 98768, 192110, 121379, 134186, 161583, 201465, 14220,
    144963, 155925, 24588, 101782, 105818, 165914, 248742, 216117, 166669, 145592, 43745, 14125,
    299719, 193289, 26988, 199359, 353348]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, -8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [22261, 63118, 38371, 222130, 104147, 75571, 54867, 50768, 22861, 9172, 22456, 30012, 127325,
    31223, 37844, 120074, 231181, 215066, 146823, 51651, 48444, 129447, 104951, 55806, 215155,
    91807, 120286, 215196, 37329, 192184, 22565, 30034, 170267, 89533, 10121, 24292, 23672, 75826,
    127989, 338663, 121379, 249309, 210866, 112981, 215042, 103444, 104940, 91011, 104975, 55881,
    37627, 109657, 196253, 98768, 12121, 12144, 207191, 154276, 36190, 53423, 101782, 3835,
    225039, 248742, 68884, 216117, 145592, 43745, 14125, 259353, 140312, 223091, 61754, 353348]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, -8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [40274, 222130, 129949, 104147, 127062, 50768, 83161, 80281, 9172, 37844, 127325, 76318, 136626,
    31221, 281728, 98396, 35297, 231181, 242879, 1242, 146823, 318459, 163285, 51651, 63278,
    309318, 215042, 914, 131192, 192184, 22565, 63214, 64284, 80754, 104940, 22880, 75826, 10078,
    215196, 64331, 127570, 23436, 117962, 83838, 243178, 191345, 131414, 177494, 103444, 89533,
    23672, 38498, 76613, 232158, 31448, 338663, 33696, 196253, 159381, 160950, 243122, 145860,
    120930, 36190, 170676, 121379, 134186, 53109, 285192, 2743, 43298, 105341, 181591, 43832,
    68884, 78772, 281498, 216117, 43745, 14125, 37749, 192686, 184315, 259353, 228049, 244724,
    6198, 244857, 250016, 237177, 73042, 179637, 223091, 277174, 26988, 234380, 349208, 240738,
    88147, 311010, 118835]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, -8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [43, 22261, 54774, 34154, 257010, 35277, 52, 22350, 100777, 178, 75571, 9172, 100666, 22853,
    27538, 98415, 22565, 222130, 29871, 232082, 48267, 54956, 127325, 55027, 104147, 380, 83294,
    104096, 34755, 55219, 271085, 37844, 219432, 231181, 83202, 22456, 86825, 215066, 31223,
    246965, 119961, 215042, 200155, 34836, 219500, 33643, 31477, 63278, 242972, 131675, 34527,
    49558, 1242, 146823, 243091, 83344, 31654, 40475, 51651, 127404, 50934, 22880, 89330, 27878,
    55749, 1452, 243030, 215196, 338663, 23436, 129447, 89533, 10256, 144692, 100797, 146849,
    103444, 64284, 104940, 1035, 76040, 76613, 248904, 34297, 76370, 37627, 82379, 10084, 159228,
    295099, 192184, 261435, 237331, 1108, 48444, 80559, 77937, 28399, 23831, 101117, 10478, 1466,
    129464, 266024, 170499, 188688, 80815, 82229, 176304, 297614, 215609, 98808, 92618, 89657,
    78061, 256244, 77409, 52808, 76983, 56623, 136939, 262321, 29088, 119145, 171325, 260881,
    3835, 58953, 29179, 281498, 216117, 14096, 14125, 105896, 76551, 76770, 252667, 183524, 98597,
    23460, 160500, 232158, 153575, 188681, 37598, 23264, 196253, 190083, 243233, 32219, 117962,
    80657, 56263, 101166, 81191, 241542, 236097, 146577, 165298, 36190, 82409, 11694, 51232,
    185923, 164980, 163494, 28537, 183220, 154133, 165412, 50373, 92809, 220096, 121477, 83838,
    195329, 121965, 105027, 240336, 129628, 121171, 340158, 38850, 128160, 11395, 104736, 104009,
    191345, 53423, 48712, 241630, 284519, 12547, 275853, 319150, 240835, 66067, 101649, 307540,
    232739, 2902, 24606, 58452, 67857, 307499, 225039, 295168, 52832, 159567, 93949, 196845,
    166863, 210866, 267513, 41840, 68884, 236350, 276445, 34038, 114964, 145592, 43745, 216137,
    54207, 128641, 289223, 24206, 114993, 25033, 99102, 14184, 340761, 275865, 101917, 263506,
    329214, 192686, 195569, 69918, 190523, 208240, 257309, 273427, 149416, 259353, 190625, 345031,
    195696, 251983, 59297, 17389, 238830, 222901, 71504, 140312, 221949, 268368, 220681, 309083,
    301015, 333085, 317670, 97220, 61798, 305882, 184963, 73637, 237529, 292613, 324017, 234380,
    231323, 351298, 300063, 327818, 110798, 351486, 108523, 74515, 262943, 126721, 269900, 281673,
    195190, 117644, 248882, 310858, 260687, 22082, 142993]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [82018, 54784, 54867, 34746, 91511, 27552, 27628, 127062, 246899, 202226, 22737, 63214, 34243,
    10498, 113820, 155067, 54368, 219518, 82313, 48330, 252612, 23554, 11045, 23820, 50736, 31303,
    155276, 215155, 10047, 114151, 56178, 33696, 78037, 271107, 144540, 3813, 210704, 110213,
    135339, 37895, 37605, 1413, 219625, 1061, 64185, 164737, 120256, 196601, 238007, 147200,
    238029, 247292, 57685, 241278, 154295, 24048, 317095, 285192, 135110, 87532, 119180, 67835,
    48765, 138250, 200373, 54160, 15054, 101835, 78772, 271263, 25973, 113071, 107216, 167075,
    244261, 192749, 116905, 160059, 299765, 17655, 332108, 309131, 278971, 300168, 144094, 107829,
    97541, 313737, 21959, 151837, 246842, 169937]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, -8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [82018, 54784, 54867, 83075, 50768, 63118, 38371, 34746, 23221, 27628, 9288, 22737, 246899,
    127135, 104239, 30012, 120074, 155067, 86701, 54368, 113820, 82313, 91807, 120286, 170267,
    82213, 219518, 10997, 63320, 136673, 10125, 23820, 1413, 219625, 215155, 127989, 55881,
    114151, 56178, 109657, 37329, 98782, 78037, 144540, 3813, 210704, 110213, 135339, 112981,
    219456, 37903, 155276, 113793, 55806, 23120, 238007, 215226, 147200, 220007, 12144, 38796,
    57685, 65356, 154276, 144241, 121416, 102942, 135110, 201648, 119180, 83891, 166322, 51526,
    261308, 248750, 15054, 24965, 25973, 3203, 107216, 167075, 244261, 116905, 341156, 295441,
    160059, 103132, 294170, 296549, 193289, 299765, 17655, 8876, 20163, 61702, 61754, 353348,
    21959, 151837, 269915, 246842]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, -8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [54867, 83075, 242772, 31172, 127135, 23229, 34243, 52958, 29874, 155067, 23554, 50736, 76146,
    120286, 252612, 219456, 170267, 82213, 63320, 10997, 131075, 144964, 115253, 120245, 136673,
    28131, 91761, 55806, 215155, 10047, 117985, 114151, 104409, 191295, 109657, 37329, 78037,
    247175, 114506, 112721, 210704, 112981, 15119, 113762, 321713, 10125, 37903, 23353, 113793,
    219625, 64021, 127989, 56031, 236622, 41257, 219657, 117846, 98782, 147200, 238029, 220007,
    11581, 12144, 23644, 288952, 65356, 154276, 144241, 121416, 225110, 236299, 57051, 35952,
    13100, 147778, 102942, 135110, 92898, 201648, 121638, 87532, 119180, 249501, 14684, 215565,
    200373, 261308, 248750, 15055, 101835, 145737, 84005, 14036, 201014, 115690, 291141, 49040,
    167075, 178561, 341156, 295441, 160059, 130581, 296549, 193289, 17655, 20163, 61702, 292581,
    163370, 117359, 133516, 269915]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [54867, 242772, 27628, 155147, 127062, 127135, 34243, 246899, 64344, 127171, 23554, 50736,
    82213, 98448, 63320, 48330, 219676, 76146, 117832, 131075, 219456, 11045, 56148, 31303,
    117985, 10997, 252612, 25315, 144964, 115253, 3851, 170267, 28131, 23820, 215155, 10043,
    109657, 271107, 207411, 112721, 110213, 87316, 113762, 321713, 10125, 114341, 23353, 37605,
    113793, 219625, 111131, 64195, 56031, 41257, 219657, 196601, 238029, 220007, 11581, 12144,
    23644, 251535, 57685, 241278, 258731, 191673, 161638, 225110, 121519, 102942, 290992, 112649,
    87532, 138250, 58481, 215565, 216061, 200373, 54160, 261308, 15054, 101835, 145737, 201014,
    84408, 115690, 91176, 69116, 291141, 259059, 244261, 192749, 116905, 295441, 107696, 279420,
    17655, 284110, 20163, 292581, 126063, 224736, 199359, 202060, 117359, 21959, 133516, 151837,
    269915, 344977, 246842]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c38c0 : List Nat :=
  [35277, 40274, 22350, 37837, 82018, 85303, 246899, 9172, 127062, 40914, 27538, 100655, 22565,
    155147, 83161, 63278, 35297, 158874, 34755, 219432, 40869, 200155, 104113, 29871, 37649,
    27628, 40956, 48267, 27601, 50736, 144830, 104096, 55027, 232092, 380, 164388, 33629, 203213,
    309318, 154033, 281754, 261766, 271085, 9575, 214889, 48283, 38353, 91835, 131590, 127171,
    200183, 111863, 281728, 120291, 34243, 31221, 215042, 82379, 49558, 111854, 63732, 63611,
    234864, 196601, 127570, 23554, 225903, 270115, 120256, 41334, 33643, 64284, 22880, 31448,
    48330, 131629, 184857, 153738, 146849, 219490, 41104, 31303, 114341, 27878, 28405, 152016,
    155481, 203614, 338663, 175582, 33696, 51651, 103444, 1452, 80815, 226043, 914, 91724, 146805,
    222179, 56148, 1027, 10256, 55749, 242219, 243030, 35617, 173151, 31477, 11045, 252667,
    101100, 37605, 64637, 1466, 232158, 31813, 83382, 200883, 76551, 38498, 56681, 144863, 64185,
    37598, 23278, 86936, 89308, 145860, 41650, 147338, 11364, 56623, 39337, 127831, 132292,
    102669, 135188, 39063, 77937, 28399, 64490, 41389, 160500, 64166, 213734, 160950, 282541,
    238029, 271107, 81191, 13004, 236097, 101033, 221558, 170676, 241278, 130454, 134634, 260809,
    92811, 121950, 42330, 38850, 11930, 12506, 56662, 48712, 243572, 34580, 131414, 223441, 53477,
    77659, 101348, 221493, 32472, 13836, 28655, 211832, 67293, 143403, 134683, 270137, 231234,
    138830, 170499, 89416, 190083, 119077, 32219, 104804, 225056, 117962, 78061, 38796, 275807,
    146577, 262140, 2396, 327390, 92709, 56777, 236286, 66534, 144273, 120814, 252418, 2041,
    82417, 267433, 163494, 99733, 184229, 57088, 121965, 112379, 285192, 11945, 191636, 50642,
    53409, 144964, 345595, 4478, 4496, 101732, 143344, 138143, 93750, 122283, 214103, 42496,
    122297, 4583, 148005, 226612, 43832, 171325, 87532, 295099, 260881, 67835, 216016, 2902,
    106227, 231518, 110191, 132435, 216061, 110213, 147653, 177387, 148158, 24694, 263486, 77647,
    82665, 68255, 265437, 275311, 276428, 225925, 191769, 284888, 166568, 67301, 165067, 25870,
    115485, 43872, 78772, 159287, 84408, 132182, 118466, 136922, 81079, 196253, 243233, 92618,
    302178, 154242, 173382, 171139, 128020, 183070, 36190, 1901, 176783, 249077, 65821, 11694,
    103537, 51780, 220095, 65481, 49682, 129628, 210033, 234999, 325565, 241630, 12547, 275853,
    207411, 276345, 103580, 80719, 144719, 101649, 257868, 222425, 13374, 93700, 176568, 42467,
    106105, 92357, 13418, 105341, 148268, 148295, 210202, 77597, 231800, 165569, 253397, 261928,
    48765, 67857, 166819, 138250, 49724, 114602, 93945, 138926, 48581, 267513, 53173, 4642,
    138938, 42612, 14715, 87316, 130002, 170785, 138953, 224217, 232914, 219891, 195504, 302627,
    52084, 42820, 132501, 138737, 32515, 247626, 171628, 247637, 66339, 41953, 138769, 200974,
    15054, 68884, 101835, 190178, 99805, 43745, 32126, 54685, 177487, 14096, 251178, 289223,
    24206, 271263, 53523, 129720, 267676, 84422, 15776, 115926, 161956, 161970, 350020, 237382,
    259059, 184315, 244261, 192749, 317522, 154607, 69918, 279676, 285687, 139593, 216638, 220442,
    178272, 275978, 294087, 167401, 269999, 116905, 273427, 107696, 259353, 256537, 123405, 32895,
    17389, 302659, 251354, 364103, 271580, 95330, 244857, 178885, 268233, 328447, 140233, 149678,
    289453, 132759, 270613, 193367, 328107, 283307, 276927, 128844, 211270, 315618, 280568,
    346957, 131483, 275470, 221684, 271801, 134424, 172108, 244970, 272698, 30680, 174540, 285933,
    221701, 72349]
private theorem eq38c0 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -4, -1) (1, 0, 1)
  c38c0 = m38c0 := by decide +kernel
private noncomputable def c38c450 : List Nat :=
  [18159, 158039, 140739, 264288, 342567, 282058, 269190, 357086, 8073, 73042, 274089, 223091,
    277182, 213021, 174685, 354530, 224146, 284791, 277257, 305580, 282197, 351144, 336384,
    125206, 239361, 278259, 282217, 125304, 19407, 258478, 360509, 360459, 313265, 321111, 125614,
    323959, 336603, 125765, 281557, 158708, 150969, 284110, 234276, 8876, 269450, 234380, 276041,
    107829, 304715, 327960, 133245, 282316, 237552, 20688, 274322, 223291, 349208, 328501, 350726,
    205891, 169437, 288673, 313737, 240775, 88147, 286594, 47499, 74515, 209955, 310985, 277800,
    248556, 74872, 310453, 27309, 342014, 339965, 327072, 98031, 248866, 27317, 113640, 219295,
    47955, 269840, 360043, 21959, 126721, 151837, 117644, 136575, 344977, 246842, 274469, 22082,
    52503, 142993]
private theorem eq38c450 : m38c0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -4, -1) (1, 0,
  1) c38c450 = m38 := by decide +kernel
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -4, -1) (1, 0, 1)
  (c38c0 ++ c38c450) = m38 := (fastChain eq38c0 eq38c450)
private noncomputable def c39 : List Nat :=
  [43, 54774, 40268, 49465, 37269, 27593, 54784, 27472, 129949, 397, 178, 117, 54937, 214909,
    109531, 109572, 113820, 54368, 63439, 50823, 55561, 64348, 119707, 55219, 40292, 246917,
    242810, 104239, 27552, 136153, 103433, 163285, 214095, 40789, 160461, 48304, 38407, 82313,
    35696, 127613, 64611, 86701, 119825, 318459, 246965, 185212, 77175, 120406, 1061, 30078,
    10498, 31654, 23441, 76370, 250452, 278834, 100324, 243365, 3631, 3851, 219456, 1579, 24286,
    23831, 55607, 219625, 10854, 188688, 265293, 226227, 83788, 343851, 121519, 127854, 260876,
    159430, 176545, 222449, 52607, 120734, 1552, 23375, 23050, 10847, 10199, 127986, 248904,
    10478, 202554, 202462, 23680, 164737, 1628, 56178, 188871, 131799, 56310, 100381, 57685,
    247338, 103832, 102876, 82409, 92175, 249339, 236868, 220096, 129985, 185553, 118054, 25372,
    109863, 241220, 152781, 267538, 121630, 186229, 186045, 200261, 251616, 147947, 242372, 36041,
    175731, 58854, 115253, 222464, 51526, 258855, 253079, 25973, 293230, 14135, 37485, 105896,
    207735, 52885, 182257, 143473, 340516, 29484, 190677, 32918, 329257, 299765, 319448, 268195,
    309029, 71253, 204472, 59768, 46313, 360430, 250016, 240663, 125236, 223142, 180073, 182673,
    26988, 224736, 73768, 277616, 300168, 144094, 358997, 310349, 255382, 288577, 296248, 74438,
    195179, 22021, 113730]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, -8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [43, 54774, 34154, 257010, 27593, 104138, 54784, 34746, 54937, 214909, 178, 22456, 113820,
    54368, 119707, 129949, 54956, 104239, 50823, 137217, 146823, 40292, 38407, 83202, 247020,
    27552, 246917, 136153, 231181, 55219, 242879, 98415, 109572, 282399, 86825, 214095, 103433,
    318459, 82122, 82313, 23820, 22737, 1413, 1061, 31654, 246965, 23831, 82229, 250452, 215196,
    131372, 10498, 207145, 243365, 261435, 160461, 242810, 48444, 89533, 104940, 55607, 35604,
    10199, 219625, 55811, 188681, 1628, 10084, 77992, 50373, 56574, 83838, 136939, 262321, 127840,
    43298, 145943, 200777, 232720, 52607, 76770, 50934, 89330, 10174, 23050, 76040, 183524,
    248904, 1242, 10478, 202462, 164737, 188688, 64034, 56178, 2169, 11482, 98808, 78037, 258110,
    57685, 120930, 247342, 82409, 155197, 65911, 51232, 65429, 220096, 131192, 105027, 114269,
    340158, 11395, 104736, 284519, 267538, 192142, 319150, 240835, 122915, 66067, 231496, 186229,
    40521, 115231, 104021, 154306, 14469, 186045, 200261, 270958, 181591, 147947, 58838, 144540,
    152157, 58854, 198285, 307499, 192184, 3835, 210704, 86097, 166863, 106763, 135339, 281498,
    114993, 105896, 113071, 207735, 190390, 237413, 113296, 190625, 345031, 228049, 217103,
    299765, 268195, 71253, 204472, 59716, 269095, 360430, 250016, 141164, 240663, 179637, 182673,
    277555, 26988, 73637, 324017, 300168, 144094, 110798, 327983, 213300, 246316, 282425, 288628,
    74438, 335478, 195179, 118835]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, -8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [43, 54774, 34154, 257010, 40268, 75571, 100777, 127272, 22853, 222130, 113762, 22456, 178,
    50819, 137217, 215066, 40292, 55219, 221452, 64348, 54956, 82213, 146823, 282399, 98415,
    48304, 246965, 77175, 127404, 64195, 219676, 215196, 211729, 23831, 64023, 160537, 250452,
    297614, 35696, 111922, 31654, 64611, 10084, 144692, 117832, 64331, 86899, 215214, 252612,
    40475, 31510, 261435, 219456, 24258, 321713, 89533, 1679, 24286, 104940, 89330, 183524, 1242,
    55811, 104539, 82229, 127613, 2169, 183220, 225110, 11242, 25315, 127840, 176545, 231496,
    84181, 43298, 14400, 211029, 3851, 237331, 54207, 1108, 48444, 76770, 28131, 23820, 55607,
    35604, 76613, 248904, 1166, 23249, 10478, 111131, 129464, 76370, 188681, 188688, 41257, 37627,
    219657, 109691, 131372, 51043, 98626, 11482, 98808, 89657, 101492, 323028, 220007, 12144,
    93602, 252973, 82409, 42158, 120843, 191673, 191681, 83838, 121519, 39301, 118054, 258551,
    136939, 262321, 340158, 11395, 104736, 128218, 176841, 135025, 290992, 138449, 240835, 78293,
    235062, 4417, 186045, 270958, 181591, 58839, 144530, 115253, 307499, 192184, 3835, 52832,
    166863, 105527, 201016, 114993, 105896, 69350, 287383, 107047, 267017, 227340, 16948, 149416,
    345031, 270497, 261566, 268195, 360221, 309029, 204472, 270554, 268256, 59768, 303576, 73637,
    224736, 324017, 323524, 180540, 274713, 199498, 282425, 246398, 197510, 117359, 272579,
    113730, 272250]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [54774, 257010, 34154, 40268, 49465, 37269, 214831, 48231, 127003, 49511, 224034, 117, 40292,
    129949, 109531, 113820, 113762, 127272, 275260, 64348, 246917, 242810, 137217, 221452, 136153,
    109572, 86786, 50894, 27552, 318459, 160537, 248711, 219676, 237909, 219456, 28101, 154019,
    127404, 23831, 1061, 35696, 31654, 64611, 164532, 31202, 104388, 185212, 77175, 89535, 1679,
    127986, 31335, 64195, 37627, 83602, 143085, 100352, 109855, 160461, 225682, 48304, 38407,
    24258, 30078, 117832, 252612, 127613, 86701, 83788, 191868, 30453, 243365, 235023, 3631,
    261435, 1108, 24286, 23375, 35604, 10847, 98597, 23249, 1072, 104539, 41257, 890, 75976,
    38525, 11027, 120225, 31510, 65199, 225110, 191681, 121519, 176841, 176545, 211029, 181591,
    3851, 198049, 105633, 24802, 43678, 192075, 190353, 120734, 1579, 28131, 23050, 183524, 23377,
    10478, 202554, 111131, 23460, 219657, 22979, 88954, 146926, 323028, 127631, 131799, 252973,
    308651, 100381, 53330, 42158, 267525, 320093, 147307, 191844, 39301, 236003, 11395, 135105,
    211057, 192142, 203236, 147842, 78292, 192273, 14400, 222449, 251616, 147947, 14579, 58839,
    58392, 175731, 253038, 207457, 152157, 115253, 220185, 267615, 87548, 3835, 267627, 37461,
    66316, 307517, 270336, 24835, 172845, 285245, 106744, 39759, 4847, 287383, 111229, 148669,
    202818, 160060, 259329, 345031, 289396, 337005, 270497, 360221, 268256, 273580, 59768, 360430,
    271987, 250016, 337355, 361227, 19978, 303576, 26988, 321210, 357135, 224736, 73768, 300168,
    269424, 358997, 180432, 274713, 199498, 246398, 197510, 117359, 50111, 30858, 231375, 356301,
    109194, 22078, 246879, 113730, 272250]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [54774, 35277, 34154, 219432, 75571, 146, 155147, 22861, 113762, 127272, 48231, 9245, 251513,
    219417, 214831, 50736, 242772, 27695, 262, 104110, 219456, 9332, 172802, 82213, 34755, 37649,
    50235, 85434, 88426, 83294, 275262, 164388, 98465, 34243, 261766, 234821, 271085, 31221,
    91618, 102389, 242972, 9780, 242699, 117807, 63439, 86786, 80358, 23022, 219500, 302055,
    158935, 297186, 317393, 196947, 215142, 27878, 134916, 260731, 37627, 104496, 23278, 98597,
    23377, 76613, 1166, 23249, 219657, 231055, 219676, 215196, 145696, 230655, 185168, 155067,
    99933, 31510, 83602, 55365, 49558, 29949, 55741, 23831, 63960, 80431, 10458, 1466, 111917,
    10997, 265275, 267340, 155497, 120184, 240812, 131619, 23554, 64344, 1108, 224310, 76551,
    23353, 175465, 80815, 28767, 252612, 164532, 24286, 111131, 76370, 37598, 1629, 53029, 219576,
    75976, 326484, 170193, 153738, 211729, 263213, 146849, 10633, 91659, 56200, 127404, 37605,
    64195, 50966, 76273, 27902, 131075, 251590, 64284, 320516, 127418, 50283, 31335, 76146,
    103444, 321713, 28131, 31305, 10478, 243016, 183524, 101117, 35604, 56031, 196998, 190083,
    65133, 155218, 196259, 101482, 162393, 166017, 236561, 146577, 251535, 12235, 185261, 166097,
    145860, 166720, 42097, 209188, 215513, 104725, 213734, 196253, 104804, 36134, 51401, 238029,
    54074, 101492, 220005, 11581, 12144, 30357, 171139, 93602, 165298, 327390, 92709, 91034,
    127765, 144889, 131909, 24415, 176769, 176494, 215691, 120814, 53338, 249077, 190113, 236581,
    65826, 11694, 25254, 138031, 50666, 37919, 258731, 134634, 163494, 153172, 162651, 163543,
    225110, 11242, 121519, 77409, 172892, 118054, 65564, 258551, 191636, 278030, 42385, 104009,
    222301, 191345, 53409, 92856, 13125, 144964, 231496, 192273, 51973, 88513, 77647, 36462,
    270315, 29303, 123204, 165871, 114850, 165067, 43739, 201014, 14096, 54207, 30116, 276469,
    48506, 160950, 90971, 248759, 226269, 203659, 3307, 81136, 39168, 249454, 209240, 219765,
    267360, 267417, 54427, 161630, 3475, 195297, 51780, 120712, 13063, 267433, 161638, 152009,
    51802, 93642, 249100, 191681, 39301, 121965, 24543, 112174, 109861, 48712, 241630, 102942,
    247175, 12547, 176841, 92898, 247196, 13197, 138449, 93047, 271175, 105234, 132391, 230063,
    156164, 226889, 78293, 81422, 211029, 223653, 235062, 191386, 243572, 191904, 101295, 122283,
    215817, 14579, 148268, 110115, 110134, 92405, 106150, 105439, 235541, 98979, 58839, 58392,
    226612, 267594, 171325, 295099, 115253, 24606, 37424, 267619, 58495, 58953, 58964, 106275,
    221853, 267641, 210853, 267513, 243918, 51608, 105633, 248722, 316391, 143420, 176692, 105716,
    50017, 305934, 285245, 24151, 68884, 84394, 15119, 165092, 101835, 261435, 94070, 3181,
    185408, 66456, 112496, 11171, 11482, 80643, 99977, 200878, 155690, 308651, 101033, 267525,
    2061, 183584, 166255, 220175, 128218, 267440, 13171, 135025, 319150, 102980, 241310, 13268,
    226866, 12632, 3581, 93700, 196237, 4417, 42453, 66115, 98940, 92342, 101732, 106105, 51961,
    138176, 267488, 34580, 77589, 215987, 224895, 266824, 67821, 165569, 266949, 37412, 198285,
    87548, 191963, 192184, 3835, 258820, 58935, 132077, 58508, 49724, 216061, 243895, 42598,
    165688, 101350, 221493, 43649, 211832, 220332, 78666, 25862, 68297, 12838, 216106, 39673,
    251103, 39742, 67458, 135356, 302621, 24982, 90425, 14125, 30574, 93449, 58652, 101851,
    118491, 36199, 12380, 247157, 129628, 122897, 128266, 92357, 192354, 3779, 138600, 240423,
    106231]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [94214, 257916, 105527, 275297, 66316, 41949, 105739, 14094, 181848, 128668, 99102, 209384,
    102279, 291046, 275865, 311701, 328662, 326590, 291141, 331278, 319209, 119609, 321844,
    291178, 345751, 328730, 241082, 318531, 81660, 15676, 274516, 177798, 318553, 267676, 235178,
    314830, 287383, 186339, 107071, 4962, 186386, 204013, 36528, 207784, 328761, 216385, 227289,
    267824, 174059, 148669, 267893, 69878, 69918, 90610, 116374, 182109, 267935, 202818, 227661,
    267984, 149216, 294141, 268009, 363716, 16836, 149266, 359490, 99214, 220571, 268048, 16948,
    220605, 214169, 5762, 16974, 247783, 139917, 273427, 53631, 107729, 157287, 247814, 186744,
    352116, 59207, 345019, 305101, 295501, 40590, 217103, 340866, 359928, 84679, 313954, 359937,
    270497, 360221, 351889, 90781, 140182, 209594, 273523, 294236, 309544, 79311, 178866, 359969,
    208432, 268256, 351905, 270641, 274653, 268316, 222901, 328614, 224605, 233613, 17550, 279420,
    45292, 268357, 329227, 149760, 6708, 268400, 309083, 17639, 301015, 328459, 268419, 268447,
    314031, 212584, 347764, 268462, 275470, 87988, 81824, 95625, 134404, 172108, 18095, 140617,
    168154, 348770, 30680, 153684, 187157, 72219, 302119, 193900, 268517, 157969, 95719, 239272,
    266519, 158039, 72399, 133892, 133908, 268563, 314084, 45965, 254519, 268581, 248060, 39854,
    245149, 46015, 301163, 268608, 103246, 263128, 193957, 39876, 268665, 18357, 217809, 124437,
    251643, 145241, 268729, 268739, 60238, 206248, 268761, 268790, 179218, 338266, 179256, 18475,
    343336, 124732, 194077, 145442, 304983, 258280, 179298, 187484, 314169, 72642, 361788, 140947,
    140969, 233990, 164155, 150426, 268899, 268915, 268940, 309501, 293400, 72762, 202328, 268995,
    269017, 217895, 269082, 269107, 18874, 256756, 250002, 342567, 269158, 198972, 260029, 269190,
    73004, 357086, 19006, 265650, 73360, 141463, 335880, 96942, 326190, 141509, 269280, 47017,
    288395, 269299, 19839, 323959, 269327, 281713, 245897, 125765, 337355, 289186, 361227, 269360,
    269401, 331108, 293754, 152697, 321172, 20148, 20163, 284127, 61702, 73620, 130836, 292581,
    218538, 54331, 61864, 221215, 61900, 169350, 180147, 325172, 155445, 224736, 269424, 269450,
    234380, 269491, 334173, 218697, 73933, 130867, 136510, 327969, 307008, 345357, 74062, 62321,
    269593, 235399, 246288, 189851, 218859, 201137, 349208, 213387, 328501, 274713, 234595,
    108269, 199498, 360007, 348955, 310391, 201188, 246398, 111438, 197510, 288673, 62555, 117359,
    281239, 237584, 62581, 328985, 74515, 307121, 74599, 229652, 269750, 30846, 288769, 332312,
    286664, 279111, 74997, 210729, 142654, 209937, 21834, 209000, 200008, 241961, 293809, 188449,
    276140, 27317, 356301, 109194, 221302, 219295, 195116, 269808, 175247, 98133, 27348, 269840,
    360043, 269859, 21959, 151837, 344977, 221749, 99524, 22082, 113704, 176266, 195221, 234806,
    98320, 48139, 230597, 118865, 221430]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44c0 : List Nat :=
  [40268, 52905, 257010, 37269, 40292, 127062, 22456, 48196, 27538, 221452, 80336, 40869, 232092,
    224034, 9172, 100655, 83161, 34832, 82087, 50815, 33643, 246951, 158874, 63278, 232511, 22555,
    48304, 53943, 85352, 200155, 98448, 235952, 226075, 169970, 120005, 27964, 75662, 271068,
    28101, 143054, 55027, 282397, 137217, 203213, 270115, 9575, 111863, 380, 154019, 215042,
    64023, 102381, 86645, 23460, 10886, 113830, 215107, 127171, 10256, 136922, 183178, 215214,
    237909, 91835, 235732, 111854, 234864, 64490, 48330, 338663, 120358, 31375, 64611, 29871,
    51651, 77175, 265749, 83310, 24258, 1579, 28405, 55989, 247070, 160537, 170388, 890, 203614,
    35696, 56148, 135060, 55749, 1051, 164710, 48376, 232158, 10984, 235678, 55675, 41257, 23403,
    243030, 109691, 10756, 143085, 1679, 22880, 100824, 1072, 152016, 64166, 248711, 226043, 1312,
    88679, 237729, 133975, 2041, 121086, 224416, 87218, 136716, 38850, 120734, 41104, 77937,
    159009, 144863, 160500, 170499, 117878, 89416, 91724, 297405, 109894, 165188, 119077, 219753,
    225056, 131895, 271107, 41601, 224849, 236286, 66534, 170676, 65821, 196811, 220095, 104832,
    30453, 25315, 128149, 11914, 30258, 133669, 240865, 236241, 222399, 297697, 258779, 235023,
    191360, 247231, 184208, 253397, 261928, 3851, 166819, 39063, 146046, 67293, 288987, 190353,
    164688, 103905, 219921, 159041, 155807, 113841, 219965, 89482, 37357, 32219, 41500, 51191,
    260788, 89657, 211976, 236097, 128039, 307378, 137357, 166092, 183070, 131732, 82417, 320093,
    50439, 130454, 165398, 92811, 56623, 85956, 210033, 122000, 50642, 35980, 29092, 162760,
    39359, 275853, 58731, 191885, 207411, 185952, 147842, 106042, 13346, 176547, 13374, 2743,
    43284, 197014, 216146, 200255, 4496, 222441, 14563, 93750, 251616, 131414, 148005, 58400,
    87532, 253038, 131429, 52007, 171352, 138250, 175775, 29179, 52834, 173865, 106310, 54160,
    37444, 105496, 12679, 87316, 132501, 156400, 170892, 28659, 185399, 134683, 28685, 132540,
    181811, 171697, 81557, 294748, 102548, 220359, 24206, 118466, 64152, 28399, 49572, 92618,
    89502, 146926, 34374, 128009, 128020, 103832, 77343, 36190, 221558, 164913, 130472, 57844,
    260809, 153594, 85609, 247461, 262321, 92243, 77429, 201642, 303841, 243857, 105134, 34985,
    198215, 238092, 84181, 14400, 147914, 15349, 4438, 42467, 248916, 66850, 105341, 138143,
    177316, 267578, 58360, 138560, 181761, 43832, 66906, 83891, 260881, 67935, 132435, 87285,
    176971, 191715, 202543, 48581, 243812, 4642, 261308, 68044, 156390, 222049, 24800, 270336,
    24835, 32539, 171628, 271224, 42971, 172748, 200974, 192075, 68870, 236350, 84408, 93409,
    43745, 106845, 94137, 261748, 67592, 48997, 162781, 340761, 161109, 258116, 69005, 91176,
    276540, 265816, 252394, 335506, 181934, 144581, 90499, 271328, 181948, 161956, 213834, 216361,
    296503, 115982, 350020, 237382, 341702, 271033, 211500, 16119, 271395, 224935, 271423, 192749,
    263698, 178272, 300856, 330535, 301983, 162867, 139862, 107696, 259353, 293639, 271481,
    244773, 264172, 337005, 251354, 251361, 271566, 271580, 308723, 44901, 273512, 270554, 193367,
    214710, 71491, 95466, 26340, 306548, 271664, 345137, 328348, 233727, 71635, 348129, 270681,
    271770, 271785, 265578, 259500, 154825, 244941, 88645, 271801, 134424, 288062, 162194, 338797,
    285933, 271814, 220888, 220902, 221701, 271865, 200481, 150410, 248195, 292161, 60495, 163916,
    245455, 187548, 286082, 359106, 60633, 270985, 284494, 360228, 18936, 271987, 362283, 274089,
    272067, 26888]
private theorem eq44c0 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -4, -1) (1, 0, 1)
  c44c0 = m44c0 := by decide +kernel
private noncomputable def c44c450 : List Nat :=
  [327467, 335908, 333122, 158708, 125824, 26912, 303576, 97280, 169243, 237529, 321210, 169308,
    278969, 281144, 213250, 329082, 187935, 107853, 208725, 199359, 188051, 296174, 74068, 231099,
    265687, 274322, 20718, 205891, 151280, 172449, 50111, 209955, 129112, 310985, 308484, 277800,
    213607, 327072, 248866, 271045, 113640, 360616, 357323, 30903, 197240, 85223, 142910, 133598,
    293120, 142993, 310525, 113730, 272250]
private theorem eq44c450 : m44c0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -4, -1) (1, 0,
  1) c44c450 = m44 := by decide +kernel
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -4, -1) (1, 0, 1)
  (c44c0 ++ c44c450) = m44 := (fastChain eq44c0 eq44c450)
private noncomputable def c45 : List Nat :=
  [75383, 27, 37837, 126978, 54895, 52744, 246899, 50857, 164265, 49511, 40956, 49465, 35297,
    164382, 225682, 113820, 164248, 129949, 22704, 131590, 1012, 30944, 50894, 242955, 104388,
    10799, 100339, 214879, 86334, 35829, 197665, 120225, 34285, 112246, 41370, 38343, 159327,
    114341, 56681, 1255, 23485, 155481, 83382, 30078, 64107, 23074, 109855, 138830, 11045, 28360,
    171007, 215099, 914, 33710, 92601, 43123, 43165, 65942, 39326, 4518, 181591, 112700, 68255,
    172844, 173626, 200883, 252667, 104930, 104487, 127986, 64637, 41389, 31448, 65027, 282541,
    104622, 302178, 11524, 256897, 247312, 127631, 100381, 83661, 11625, 147307, 236868, 260761,
    65481, 101206, 38876, 213786, 112409, 12506, 237313, 186229, 3631, 222449, 135235, 200421,
    315160, 341879, 67301, 92444, 221619, 92454, 236790, 15054, 105837, 128637, 177487, 135361,
    315136, 4847, 4851, 177823, 279872, 272499, 350039, 198680, 353051, 139889, 160060, 139955,
    276726, 364103, 249798, 327205, 95330, 128792, 140233, 273580, 59768, 140739, 280687, 358375,
    286132, 321111, 336603, 20022, 194437, 347321, 359751, 241567, 342014, 200752, 30858, 111492,
    142660, 172647, 304911, 246842]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [80212, 22313, 37837, 52744, 100777, 146641, 246899, 30944, 131580, 80231, 164248, 98415,
    144828, 91413, 131651, 50709, 119873, 119708, 48267, 63363, 222130, 9500, 229963, 63320, 9471,
    242955, 112246, 1035, 250417, 55426, 91814, 100339, 9423, 114341, 214095, 64478, 202434,
    127135, 27936, 196601, 258513, 10799, 34285, 86334, 1348, 243062, 1452, 188688, 872, 52789,
    197665, 243091, 127613, 38343, 215066, 159327, 48444, 136911, 38763, 10084, 155481, 86899,
    64107, 64647, 120771, 127831, 186045, 84058, 129447, 252667, 104940, 10125, 55606, 222235,
    1255, 215099, 23485, 31448, 109976, 82229, 76574, 131372, 51043, 33710, 92603, 117962, 43123,
    43165, 42136, 42158, 28537, 39326, 127840, 25436, 144981, 102229, 192334, 181591, 243794,
    272491, 67301, 138830, 76770, 11045, 28360, 104388, 51709, 104487, 63930, 56681, 242219,
    236622, 1291, 88954, 144470, 98808, 104818, 232669, 104622, 302178, 189934, 56254, 81191,
    256897, 247098, 38168, 35945, 83661, 175661, 260761, 183220, 38830, 104689, 340158, 38876,
    147778, 185614, 80719, 290992, 240835, 163594, 112649, 93713, 15334, 31777, 14511, 4514,
    240412, 57452, 41797, 225039, 215555, 265401, 84258, 166863, 2913, 81484, 201584, 221619,
    93355, 270361, 106677, 105837, 128637, 203832, 315136, 113080, 279872, 107047, 272499, 350039,
    177945, 329214, 318264, 184315, 32789, 149416, 17406, 233558, 268195, 327205, 204472, 95330,
    123571, 328447, 71504, 221949, 220681, 271693, 228315, 217530, 323121, 95742, 223042, 179413,
    358375, 321111, 281557, 20022, 337928, 189822, 359751, 188202, 20767, 180540, 97759, 182817,
    281313, 135935, 272579, 246842]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [22261, 88354, 83079, 134115, 98415, 52744, 126978, 146641, 144828, 75489, 31017, 9500, 27552,
    222130, 131651, 50709, 119873, 22708, 98421, 22674, 152876, 48267, 63363, 91524, 63320,
    242687, 27937, 225682, 170191, 41370, 52958, 38326, 52920, 9523, 52789, 109657, 120245,
    113793, 35828, 86926, 55522, 31202, 1348, 131675, 129447, 89322, 120604, 1035, 55606, 51012,
    82350, 1274, 41270, 85562, 23450, 65170, 147226, 185265, 146965, 1936, 122877, 240336, 39326,
    147778, 144981, 37461, 9664, 215066, 48444, 104388, 23662, 51709, 249233, 237109, 23120,
    117985, 145520, 76574, 64238, 40475, 137993, 41513, 104818, 232669, 302178, 56240, 256897,
    207215, 144260, 232967, 78094, 77326, 120662, 56810, 57051, 41711, 29045, 213786, 269947,
    101241, 92877, 25436, 112555, 252878, 135182, 147880, 84226, 215555, 42554, 261511, 253069,
    14727, 202689, 41840, 200421, 30277, 166523, 67303, 225174, 12856, 183681, 102998, 128637,
    203832, 113080, 318264, 295326, 312087, 44117, 116192, 32789, 160060, 356040, 221949, 220681,
    212687, 217530, 135935, 316118, 221286, 21909, 49848]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, -8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [88354, 75383, 27, 246890, 82040, 37837, 126978, 146641, 164265, 9500, 54895, 91524, 75489,
    50857, 109607, 225682, 256854, 50709, 214879, 52768, 22708, 52958, 27937, 50894, 1012, 55402,
    41370, 35828, 86334, 76839, 64107, 104388, 55606, 56681, 236622, 197665, 213786, 66763,
    173626, 138830, 22613, 1348, 80311, 131675, 104437, 89535, 120604, 23662, 171007, 98591,
    170296, 91045, 51012, 82350, 56163, 1274, 720, 30064, 92601, 104818, 302178, 127631, 98562,
    185265, 236858, 1936, 83661, 65481, 29045, 121445, 196766, 101206, 127833, 269947, 101241,
    147778, 281784, 92877, 31777, 222449, 198263, 216161, 235129, 232904, 200421, 315160, 170853,
    30277, 270361, 114942, 113915, 203832, 153642, 198680, 160060, 348705, 196397, 140233, 193388,
    273580, 212687, 302822, 217530, 140739, 20767, 142205, 241567, 286761, 40721, 316118, 296393,
    304911, 49848, 360065, 191569]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, -8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [22261, 52905, 22313, 257010, 52744, 98415, 83075, 48196, 40869, 27538, 80336, 22565, 100666,
    222130, 9172, 22456, 119873, 9500, 144828, 37844, 146641, 50709, 104147, 38343, 48304, 119961,
    31418, 63363, 53943, 55027, 719, 48267, 34836, 185097, 54956, 33643, 131651, 9931, 246959,
    127135, 50815, 170267, 83202, 86825, 63752, 380, 270115, 229963, 203213, 80244, 215042,
    143054, 169970, 235952, 154019, 91814, 164248, 170191, 200155, 27936, 215066, 250417, 34527,
    63320, 29871, 24258, 64647, 52958, 28360, 243030, 120286, 338663, 243091, 159327, 252667,
    1035, 127989, 170499, 203614, 144692, 109657, 86926, 50996, 76770, 89533, 113793, 191295,
    133975, 23436, 120245, 131675, 164688, 63930, 23460, 188688, 10084, 83344, 40475, 192063,
    51651, 77937, 51709, 22880, 10169, 55749, 100824, 48376, 55675, 236622, 117985, 226043,
    104409, 64238, 100797, 144470, 109894, 332923, 104818, 89657, 288952, 119145, 171352, 215565,
    132471, 148058, 146046, 28685, 132540, 102773, 92480, 48444, 83310, 129447, 120734, 10125,
    103905, 10256, 164710, 215099, 232158, 64166, 153575, 117878, 127704, 1291, 88679, 88954,
    215609, 98626, 119077, 98808, 89502, 101166, 207378, 173382, 30236, 14204, 290477, 183070,
    250303, 144241, 175661, 76585, 121379, 51232, 121416, 11711, 196811, 183568, 183220, 85609,
    57051, 200201, 121477, 252836, 147476, 105027, 240336, 11914, 38850, 127840, 147778, 29088,
    58731, 144981, 251068, 163594, 258779, 260881, 132435, 225039, 112767, 42570, 166863, 81484,
    132501, 106576, 123152, 123182, 51617, 177426, 270332, 341879, 170892, 191773, 28659, 201584,
    272491, 67303, 14978, 42971, 68309, 190344, 85506, 294748, 202646, 203832, 24206, 64152,
    104940, 55606, 49572, 1213, 222235, 1242, 144863, 129464, 219921, 23120, 89711, 23403, 82229,
    297405, 165188, 155807, 243233, 226247, 92618, 164891, 66494, 80657, 256244, 256897, 34374,
    236097, 23644, 128020, 247098, 120662, 77343, 83661, 11625, 241674, 219789, 200312, 145873,
    12366, 130472, 166759, 28537, 271141, 165412, 153594, 92809, 121086, 81280, 39326, 262321,
    92243, 77429, 121171, 340158, 136596, 303841, 210033, 269947, 104736, 144507, 39345, 275853,
    105134, 115055, 290992, 106042, 200238, 238092, 112649, 87532, 66906, 131431, 166311, 52007,
    106203, 112721, 2902, 67935, 219834, 29179, 232758, 265401, 196845, 262350, 176971, 210866,
    106310, 253069, 41840, 37444, 261308, 93274, 36469, 87654, 166951, 84364, 221629, 115444,
    270361, 225189, 171697, 67361, 248750, 284621, 236350, 68446, 145737, 281498, 14036, 276445,
    220359, 220374, 105837, 128637, 303342, 224487, 25033, 48997, 258116, 115690, 329214, 318264,
    192686, 16119, 271403, 16168, 312087, 44117, 192998, 100153, 301983, 273376, 32789, 259353,
    315464, 130581, 134366, 140043, 143452, 17265, 59297, 233558, 26292, 71501, 71504, 221949,
    6604, 306548, 220681, 217205, 283335, 271693, 233727, 348129, 270681, 333085, 317670, 220718,
    228315, 320962, 244941, 212699, 88645, 217530, 134424, 298371, 283463, 288066, 217580, 290452,
    162194, 338797, 241852, 100195, 220902, 152410, 272031, 272060, 30736, 133080, 340080, 281557,
    97036, 335908, 286349, 191000, 158708, 20022, 256786, 47229, 163972, 61798, 292613, 169308,
    281144, 187844, 301411, 292630, 126063, 274978, 277686, 117102, 189822, 202060, 260459,
    255467, 135895, 119482, 270092, 281313, 135935, 272579, 308484, 321924, 176199, 29708, 272762,
    221286, 275675, 109279, 360616, 142858, 126763, 269915, 325585, 133598, 293120, 142993,
    102191]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [102202, 80212, 40268, 100777, 91413, 54867, 232082, 80231, 9471, 221452, 30944, 85352, 88732,
    9523, 258513, 111854, 48330, 127171, 243062, 109691, 117832, 10799, 63278, 98448, 77175,
    112246, 188681, 41257, 91724, 9423, 75662, 1348, 120604, 56148, 135060, 215155, 248904,
    237729, 111922, 31654, 271107, 188953, 25315, 13100, 207411, 173865, 315136, 105896, 164752,
    234864, 80559, 84058, 41104, 1679, 136211, 76346, 64023, 55989, 242219, 160537, 38763, 23485,
    31448, 89416, 170388, 117962, 81191, 171164, 38168, 103832, 42136, 279759, 260809, 224416,
    38830, 136716, 11395, 251761, 191885, 330881, 144719, 106241, 175775, 295168, 54160, 222049,
    247637, 152092, 66339, 271224, 93355, 128641, 271263, 162781, 278897, 192749, 178272, 300856,
    336900, 107696, 125614, 336603, 150969, 97280, 169243, 194460, 20235, 199359, 281248, 117644,
    339714, 113730]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [102202, 80212, 52, 22350, 100777, 91413, 54867, 232082, 22674, 30944, 127325, 9471, 88732,
    102378, 219518, 265805, 258513, 37903, 112246, 243062, 188681, 41257, 37329, 9423, 129932,
    136673, 120594, 136211, 215173, 39150, 135060, 91761, 215155, 248904, 34297, 266024, 82379,
    31654, 48537, 38830, 13100, 105896, 164752, 80559, 89330, 76346, 64021, 55989, 1058, 38763,
    23485, 63815, 197802, 265343, 30348, 98782, 117962, 64913, 81191, 243290, 215969, 38168,
    262306, 56388, 279759, 155591, 50373, 35952, 220144, 104712, 11395, 251761, 84172, 135110,
    330881, 201649, 14269, 114435, 307540, 278694, 119198, 13564, 106241, 159524, 295168, 156270,
    222063, 14957, 247637, 152092, 93355, 68426, 90409, 332854, 153983, 128641, 271263, 14184,
    197026, 278897, 69125, 244161, 49040, 280165, 270446, 178561, 341156, 44732, 251983, 296549,
    157578, 125593, 336603, 303089, 150969, 239584, 306898, 97280, 169243, 152719, 108523, 133506,
    117644, 339714]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [37172, 40268, 100777, 54867, 27450, 75489, 164225, 104167, 31017, 242687, 22555, 80231, 169966,
    40886, 30944, 232082, 206053, 9523, 102378, 63579, 127325, 430, 111854, 88732, 265805, 77175,
    266024, 37329, 13100, 101241, 22674, 255, 57643, 89322, 136673, 159009, 226166, 243062,
    215155, 248904, 34297, 160537, 1274, 91724, 265775, 65170, 11395, 68022, 225172, 98448,
    129932, 234864, 80761, 41104, 1679, 136211, 104953, 23819, 48458, 64021, 131766, 1058, 38763,
    152016, 41270, 85562, 98782, 34359, 42136, 262306, 80674, 56396, 279759, 65972, 29045, 122877,
    12530, 207411, 201649, 114435, 164066, 118302, 202675, 86097, 202543, 54160, 110212, 222049,
    24835, 38143, 230132, 152092, 285214, 105689, 93355, 68426, 34417, 332854, 128641, 68908,
    105896, 197026, 278897, 319198, 183946, 300856, 280165, 178561, 44732, 292384, 336603, 306898,
    152719, 219277, 344760, 133506, 49848]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, -8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [88354, 40268, 126978, 75489, 27450, 31017, 242687, 38326, 206053, 22555, 9523, 85352, 54835,
    22674, 152876, 426, 63579, 265805, 91724, 10984, 48330, 109691, 265749, 88732, 27964, 111854,
    127171, 77175, 159009, 1058, 41257, 30258, 13100, 101241, 255, 232511, 129932, 134583, 1348,
    57643, 80761, 89322, 120604, 56148, 135060, 221783, 1051, 160537, 1274, 89416, 111922, 265343,
    34359, 65170, 41601, 29045, 253038, 68022, 173865, 166622, 41104, 1679, 23819, 120582, 64023,
    1072, 152016, 64749, 1312, 41270, 85562, 41500, 302178, 146926, 166054, 243284, 215983,
    207215, 91951, 185265, 66534, 77326, 56810, 122877, 191885, 330881, 207411, 144719, 222399,
    175775, 159524, 48774, 166381, 202543, 54160, 110212, 222049, 156400, 24800, 24835, 30277,
    225174, 190353, 68426, 201422, 34417, 106845, 178272, 300856, 330535, 17109, 217162, 123738,
    71635, 212687, 271801, 244991, 95679, 271814, 220888, 221701, 225488, 187935, 199359, 262527,
    109165, 49848, 113730]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, -8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [9057]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, -4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 20 30 m54 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [9057]
private theorem eq55 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, -4, -1) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c56c0 : List Nat :=
  [27, 75383, 164248, 117, 127060, 40292, 221452, 22415, 54895, 235663, 31055, 127034, 50857,
    225682, 38343, 214879, 50807, 29871, 75662, 50235, 113820, 255, 22704, 27923, 28101, 53970,
    158874, 109531, 224034, 40956, 9732, 31424, 120005, 145368, 484, 120026, 63459, 214993,
    153551, 224024, 275262, 9989, 134076, 100929, 111863, 173124, 50894, 83229, 91618, 9657,
    154019, 111854, 23229, 83248, 98465, 91524, 120358, 64348, 1012, 82350, 136922, 76387, 890,
    64298, 50966, 88449, 749, 82130, 240812, 131629, 237909, 31510, 215115, 236077, 237890,
    184857, 102407, 10633, 143085, 252455, 1051, 41370, 100822, 164710, 215103, 206940, 161229,
    214241, 703, 173072, 10913, 87112, 50331, 171007, 31343, 23707, 104496, 76839, 89704, 88679,
    224308, 103905, 203220, 131766, 243016, 111131, 219657, 28116, 28131, 175465, 152016, 203623,
    104388, 91659, 104437, 77175, 91766, 23377, 37939, 272806, 215214, 83310, 185212, 91010,
    49895, 10458, 1175, 23375, 48376, 55841, 232158, 219921, 235670, 32175, 55983, 23460, 64166,
    111138, 3217, 164659, 28399, 1072, 10986, 164648, 89535, 159009, 159374, 219965, 248759,
    42045, 185884, 173360, 98821, 211976, 146577, 327390, 102860, 92709, 128039, 137357, 131732,
    162518, 222522, 29014, 130472, 151976, 131114, 56497, 99733, 109855, 11914, 165517, 311901,
    210033, 133669, 166241, 50642, 236774, 2743, 186200, 66763, 43284, 14400, 66783, 207450,
    261911, 251616, 135235, 215817, 14579, 311073, 135283, 289294, 148134, 192001, 121777, 28328,
    106469, 308884, 101348, 39063, 24835, 38115, 24861, 166523, 25862, 190353, 130128, 251172,
    324881, 101392, 64490, 34943, 271274, 196253, 90971, 114285, 34359, 37357, 92601, 41492,
    118916, 312993, 206211, 136653, 78061, 243284, 247312, 28907, 89504, 93602, 127631, 41601,
    219765, 215453, 98562, 24415, 90983, 35945, 146965, 83661, 215689, 236581, 121379, 173420,
    103537, 120982, 134186, 320093, 57844, 42180, 162649, 51802, 166164, 272976, 224416, 86086,
    224435, 215532, 275282, 57075, 64978, 76979, 136716, 213786, 122000, 236890, 136946, 260876,
    53423, 189117, 98914, 103607, 147914, 92357, 138143, 198263, 93750, 148268, 113862, 98979,
    57376, 223441, 114678, 253293, 257644, 232943, 266116, 232944, 195379, 263420, 67138, 52100,
    42856, 32490, 248722, 266765, 13903, 114841, 28685, 42936, 173626, 238268, 4761, 261435,
    67494, 224899, 135361, 4847, 160550, 275335, 196192, 89482, 210620, 166047, 100995, 39162,
    12144, 83788, 90046, 236858, 38168, 101550, 272899, 53330, 92151, 147126, 225112, 51248,
    40390, 165441, 30453, 183606, 252343, 101179, 236003, 201642, 205673, 109861, 24548, 237313,
    237120, 231762, 4438, 66850, 66115, 281799, 272915, 3631, 242143, 273004, 251691, 4518,
    209307, 57347, 34580, 2860, 148005, 4707, 207488, 253299, 148150, 275127, 156590, 138964,
    166440, 24708, 302627, 53211, 232187, 105610, 106535, 52086, 24127, 68255, 156619, 66316,
    29278, 94010, 114806, 24766, 183670, 242050, 271226, 68309, 15489, 50017, 12856, 84394, 39742,
    34038, 100082, 105863, 135378, 226290, 232666, 166712, 155879, 144948, 222291, 43359, 128316,
    92374, 110245, 122454, 14806, 220266, 114764, 34022, 156390, 42867, 24800, 201571, 341879,
    316391, 105716, 285245, 201422, 132182, 4851, 177823, 267735, 161942, 186349, 100114, 207764,
    263538, 36567, 190430, 272368, 273084, 177990, 213988, 216427, 309784, 211170, 119367, 273109,
    273174, 273187, 263774, 5530, 352466, 299592, 227441, 26091, 244446, 167359, 116636, 222851]
private theorem eq56c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -2, 1) (1, 0, 1)
  c56c0 = m56c0 := by decide +kernel
private noncomputable def c56c450 : List Nat :=
  [5647, 334791, 313411, 149049, 91215, 356849, 16666, 267951, 171919, 79010, 273260, 227547,
    227566, 360187, 247689, 116722, 154680, 300856, 298017, 202818, 270419, 360194, 107558,
    281511, 172944, 273343, 273344, 358402, 208197, 16902, 220563, 272617, 167708, 280230, 163775,
    167743, 331041, 273398, 273417, 5781, 70593, 160060, 94755, 90733, 353453, 278180, 87922,
    251333, 273487, 348705, 251361, 360221, 273498, 90760, 59672, 273512, 140233, 289453, 291858,
    59741, 345127, 149706, 270613, 273552, 329472, 209903, 6422, 273580, 167866, 273612, 178944,
    123984, 340545, 130669, 228405, 343208, 347281, 26467, 45712, 281921, 193788, 54722, 154825,
    150042, 349515, 228458, 134424, 172124, 45746, 273706, 281979, 157847, 134733, 353777, 272698,
    152384, 157897, 153684, 140672, 242088, 273759, 187157, 277038, 220903, 91302, 124274, 288161,
    272744, 196329, 190012, 273779, 189943, 273807, 95755, 88013, 140739, 306043, 133888, 45965,
    18235, 174598, 46028, 72451, 262820, 273833, 187265, 217755, 46168, 261359, 84912, 187319,
    84940, 274669, 18359, 153510, 95965, 302158, 7787, 145241, 268729, 359106, 282443, 235354,
    356370, 269019, 204874, 273993, 160302, 130685, 274015, 350900, 363671, 284494, 329568,
    360228, 338907, 274032, 274053, 230305, 274089, 218106, 274111, 174783, 318497, 29586, 218169,
    205039, 239524, 329587, 19522, 329622, 260114, 218198, 174854, 363846, 274127, 81964, 213113,
    53788, 125547, 269232, 332445, 189706, 269270, 336343, 133080, 272067, 245899, 360254, 333122,
    350308, 40613, 335928, 125824, 205199, 150992, 240957, 47196, 269401, 141702, 158762, 134777,
    152697, 335966, 296040, 97279, 277555, 134565, 8922, 61808, 310680, 338945, 29618, 54331,
    321210, 153099, 180141, 246052, 218617, 61933, 224992, 326910, 354189, 180175, 230495, 282312,
    218814, 304773, 329664, 274313, 350704, 237552, 362433, 205420, 336004, 113416, 97684, 328568,
    40088, 108244, 264829, 241567, 180636, 49816, 223512, 40131, 357159, 74704, 294696, 199746,
    274405, 237071, 136006, 293524, 129203, 232357, 180900, 108919, 108934, 329702, 21627, 246621,
    237084, 313565, 194869, 360270, 288920, 277800, 213607, 292988, 310453, 281597, 339965, 52472,
    200008, 241965, 221279, 231375, 286761, 109146, 240090, 176238, 357323, 62800, 355876, 274454,
    75173, 98188, 21924, 188480, 339714, 333668, 109353, 360065, 22078, 129351, 85264, 53911,
    195221, 246879, 219366, 176279, 323233, 272250, 191569, 314494]
private theorem eq56c450 : m56c0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -2, 1) (1, 0,
  1) c56c450 = m56 := by decide +kernel
private theorem eq56 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -2, 1) (1, 0, 1)
  (c56c0 ++ c56c450) = m56 := (fastChain eq56c0 eq56c450)
private noncomputable def c57c0 : List Nat :=
  [261377, 37298, 52744, 49465, 37269, 40789, 48246, 40848, 129949, 27660, 50764, 113791, 232092,
    169, 127003, 50902, 80344, 203524, 235645, 219456, 63214, 127106, 9367, 200155, 209076, 314,
    34797, 219432, 164265, 127152, 75782, 99564, 49511, 48283, 75991, 158862, 153141, 63278,
    80279, 127186, 83147, 34749, 117783, 355, 9359, 53943, 55027, 134206, 33842, 34436, 275222,
    164300, 153106, 169985, 318459, 160906, 256854, 164382, 278685, 1255, 265262, 22974, 131590,
    41162, 163066, 37236, 127263, 275279, 99572, 170117, 38566, 76116, 323358, 80591, 129953,
    176324, 100352, 158946, 667, 10886, 243045, 91872, 33710, 41177, 48318, 77937, 202554, 136900,
    30179, 23906, 720, 64057, 120225, 34457, 49572, 56681, 164737, 10078, 236598, 111986, 76146,
    10720, 35696, 31796, 48458, 1061, 84070, 88941, 226043, 64126, 159316, 136199, 1552, 321721,
    1678, 51117, 10199, 127986, 41389, 164734, 55870, 30061, 248711, 156086, 200883, 76551, 25074,
    120734, 1579, 28431, 76235, 56004, 85889, 82361, 83363, 80823, 155807, 159144, 185462, 120653,
    102876, 82407, 251726, 65394, 173437, 13051, 235528, 191855, 78186, 316382, 57148, 11364,
    121997, 33982, 247552, 80735, 312680, 138560, 38884, 161795, 86433, 166478, 38085, 114942,
    115530, 177487, 86334, 11045, 80740, 234847, 22880, 23831, 134156, 64637, 104546, 55675,
    56051, 23684, 117886, 164808, 34348, 321454, 282541, 12071, 206425, 118020, 42079, 266045,
    276282, 236841, 65775, 30219, 161612, 181419, 128020, 100381, 221975, 267417, 43123, 92133,
    215487, 188931, 85944, 48431, 137527, 267433, 260754, 54104, 252331, 136691, 38988, 112145,
    196766, 105056, 121969, 101206, 33945, 28565, 53148, 325565, 48712, 110042, 211029, 89789,
    192164, 260778, 57336, 98941, 200241, 93088, 106112, 51508, 144028, 226604, 98750, 78447,
    24644, 38901, 210113, 224383, 119272, 213809, 111332, 295000, 147434, 48870, 278602, 198049,
    270213, 185382, 222049, 123148, 14916, 43664, 247637, 66353, 173986, 115459, 52134, 236790,
    78761, 114949, 41992, 77825, 302621, 198115, 160688, 203715, 78813, 100801, 51706, 28145,
    51315, 56031, 1681, 89608, 137949, 3274, 252786, 65199, 102820, 163455, 38796, 53308, 191616,
    236624, 250302, 289148, 103832, 101033, 155187, 261742, 65417, 77345, 302558, 120963, 267525,
    185923, 50439, 2656, 147307, 51780, 103560, 295140, 236868, 163494, 155590, 83699, 89117,
    87421, 65481, 121092, 232022, 224348, 43256, 276323, 85627, 36006, 25393, 132011, 78292,
    251072, 88502, 196237, 78322, 3638, 222441, 303746, 222449, 267576, 242372, 177616, 3004,
    276413, 68768, 78464, 25746, 88563, 224217, 52051, 279868, 68149, 266989, 77647, 152234,
    132501, 41928, 106578, 14908, 307517, 123166, 240854, 67293, 134683, 114854, 132553, 156482,
    172740, 106744, 68842, 276442, 174023, 102548, 99805, 102573, 82470, 4308, 276465, 129720,
    247234, 274535, 274918, 186311, 308681, 330913, 78959, 236927, 233167, 285508, 190481, 330373,
    49103, 201792, 330493, 275404, 182152, 94549, 278092, 227621, 116830, 345960, 244577, 117022,
    95199, 135448, 364103, 267072, 189479, 44979, 128792, 268292, 132759, 88612, 242433, 87943,
    7181, 161473, 212688, 285857, 189526, 283428, 245005, 278230, 220890, 172168, 168268, 172176,
    289681, 302885, 259765, 85776, 268761, 270985, 235362, 342567, 18938, 8073, 73042, 330768,
    344900, 146304, 34683, 319070, 262573, 325057, 351546, 205101, 125614, 338366, 282678, 194330,
    275599, 248405, 19978, 73504, 49275, 235590, 350690, 184962, 33260]
private theorem eq57c0 : m56 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -4, 3) (1, 0, 1)
  c57c0 = m57c0 := by decide +kernel
private noncomputable def c57c450 : List Nat :=
  [278969, 206908, 224736, 270860, 235395, 191521, 356721, 203089, 205443, 255370, 239879, 348508,
    296235, 319122, 137099, 292863, 126661, 260612, 275657, 47841, 293538, 296366, 358282]
private theorem eq57c450 : m57c0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -4, 3) (1, 0,
  1) c57c450 = m57 := by decide +kernel
private theorem eq57 : m56 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -4, 3) (1, 0, 1)
  (c57c0 ++ c57c450) = m57 := (fastChain eq57c0 eq57c450)
private noncomputable def c58 : List Nat :=
  [27467, 9096, 230800, 30941, 22364, 9139, 27593, 89, 52905, 37837, 75512, 50215, 85303, 30992,
    30989, 242810, 63344, 31077, 185080, 82074, 258492, 75760, 27960, 524, 211008, 226075, 91502,
    176351, 40804, 155147, 50736, 35297, 828, 246899, 130259, 41091, 24286, 237105, 170376,
    222179, 76521, 251513, 234868, 80409, 240887, 55784, 160537, 1096, 155481, 86936, 64081,
    89729, 103891, 131841, 272840, 2041, 172877, 51232, 275347, 3585, 176886, 138502, 226914,
    303637, 68822, 189952, 89241, 55334, 134582, 48398, 55734, 114341, 23930, 65027, 176436,
    77233, 77253, 1734, 175596, 53292, 328360, 303404, 303264, 144272, 221823, 130332, 121445,
    65545, 57165, 42422, 135188, 32383, 210202, 28605, 91133, 128536, 177034, 136310, 177065,
    13836, 203448, 123203, 175831, 203839, 260960, 363861, 198417, 257978, 224234, 209512, 167435,
    82801, 162867, 227924, 362975, 186956, 238930, 71867, 301095, 131483, 158319, 134495, 8816,
    358864, 40648, 180876, 342014]
private theorem eq58 : m57 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -8, 7) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [54774, 52905, 89, 37837, 397, 9247, 40869, 22826, 30989, 85352, 83161, 160461, 242810, 27964,
    185056, 27538, 258492, 75760, 35297, 111940, 226012, 524, 211008, 185080, 226075, 91724,
    246899, 196947, 64081, 40804, 155147, 190036, 265755, 89137, 380, 251513, 100655, 41091,
    51691, 24286, 155481, 176436, 24310, 175596, 275807, 2041, 80912, 3585, 189952, 136153, 55334,
    158935, 134582, 164688, 41104, 23662, 50934, 241185, 160537, 160500, 1096, 41257, 65027,
    77233, 1734, 103891, 207175, 262140, 36190, 131841, 144273, 121319, 120814, 249077, 121423,
    261871, 121965, 57165, 29092, 135188, 57313, 252918, 176886, 186229, 235062, 115199, 232720,
    191360, 186255, 201336, 32383, 210202, 58360, 226612, 323624, 203448, 123203, 192062, 138769,
    68822, 191812, 204013, 36556, 260960, 363861, 350020, 263872, 360350, 209512, 70444, 162867,
    107729, 362975, 6257, 193367, 275482, 326704, 343242, 221701, 286266, 125619, 278931, 323959,
    8816, 310349, 276075, 359772, 250129, 277787, 342014, 341863]
private theorem eq59 : m57 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -8, 5) (1, 0, 1) c59
  = m59 := by decide +kernel
private theorem sp59 : fastSparse 20 30 m59 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c60 : List Nat := [9057]
private theorem eq60 : m57 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, -8, 5) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat := [9057]
private theorem eq61 : m57 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, -8, 7) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [54774, 52905, 37837, 40268, 37269, 49465, 9247, 127272, 232092, 83161, 164265, 27964, 380,
    136153, 129949, 49511, 40869, 219456, 80344, 27538, 200155, 82087, 100655, 53943, 85352,
    172802, 9332, 55027, 261766, 48304, 185056, 164382, 22555, 226012, 226075, 34436, 164388,
    164479, 219432, 155147, 196947, 256854, 23022, 219490, 10886, 164532, 158935, 131590, 104315,
    278685, 91724, 91872, 131681, 33710, 23074, 202554, 120225, 50736, 56681, 98533, 219576,
    76146, 35696, 127106, 234864, 80740, 41389, 265755, 63278, 77937, 22880, 160537, 226043,
    190036, 86334, 164688, 41104, 215140, 248711, 198049, 1679, 24286, 63914, 98597, 127986,
    64637, 1255, 55675, 41257, 89416, 23278, 32219, 190113, 137527, 191868, 39301, 114368, 11364,
    137827, 235023, 290594, 138176, 58360, 58392, 226612, 166478, 200421, 221493, 265437, 323624,
    288987, 171697, 138830, 200883, 76551, 24258, 11045, 120734, 321721, 64152, 31305, 127418,
    27878, 80431, 117886, 190083, 282541, 104804, 226269, 65199, 302178, 102820, 203659, 266045,
    271107, 102876, 120814, 2041, 130454, 258887, 267435, 137726, 80912, 136228, 196766, 121965,
    38850, 121206, 240865, 29092, 33982, 197014, 256304, 51926, 191360, 200241, 101732, 105341,
    222441, 303746, 191904, 210202, 235541, 138560, 131414, 98750, 77647, 38085, 123081, 188742,
    222049, 28655, 67293, 236790, 78753, 174023, 173642, 181848, 99805, 14096, 118466, 1579,
    56148, 23831, 37605, 49572, 160500, 82361, 76142, 155807, 196998, 224326, 101482, 146926,
    34374, 30219, 128020, 100381, 185267, 66534, 176494, 101033, 249077, 164913, 120702, 65826,
    261742, 146449, 65417, 215487, 77345, 267525, 50666, 50439, 147307, 51780, 120712, 236868,
    260809, 83699, 87421, 65481, 109788, 316994, 11818, 191681, 121519, 92243, 191636, 325565,
    281784, 57313, 93700, 186229, 211029, 223653, 235062, 200770, 78322, 3638, 243572, 13418,
    51961, 93088, 222449, 267488, 132501, 67198, 275297, 307517, 315160, 270315, 123190, 32515,
    134683, 172740, 305934, 106744, 294748, 102548, 84408, 190178, 14094, 3181, 191812, 210902,
    82470, 207368, 128668, 129720, 267676, 84422, 4935, 113102, 36556, 236927, 111229, 350020,
    329823, 78980, 178272, 275978, 198680, 336867, 268009, 162867, 157146, 247770, 107696, 107729,
    276726, 272401, 287758, 251354, 273548, 359969, 132759, 193367, 193388, 275470, 172108,
    214735, 244950, 241853, 220888, 214651, 280687, 46313, 60633, 270985, 235362, 342567, 8073,
    81900, 73042, 19006, 321111, 323959, 336603, 335908, 275600, 321145, 237513, 303576, 125977,
    235590, 343486, 169243, 292604, 169300, 278969, 187865, 151089, 180147, 205238, 61974, 224736,
    269574, 270860, 276073, 328501, 108269, 360007, 201188, 329859, 354728, 342014, 30858, 176217,
    40721, 276140, 360616, 269840, 344977, 142910, 274469, 221749, 230597, 327910, 142993, 63025,
    113730, 109505]
private theorem eq62 : m56 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -4, 1) (1, 0, 1) c62
  = m62 := by decide +kernel
private noncomputable def c63 : List Nat :=
  [261377, 40789, 52744, 127003, 27660, 246899, 158862, 127152, 113791, 185080, 160461, 242810,
    99564, 75782, 34797, 235645, 35297, 22826, 203524, 262, 158946, 137147, 209076, 318459, 524,
    134206, 80591, 38566, 176324, 55334, 111986, 89137, 237927, 211008, 275222, 34457, 91835,
    37236, 104487, 84070, 720, 38525, 153141, 41091, 136199, 28431, 136900, 30179, 164734, 85889,
    10078, 176436, 24310, 65775, 53308, 43123, 56836, 13051, 38988, 135188, 185382, 114942,
    189952, 25917, 23662, 51706, 10256, 134156, 23684, 164737, 28767, 155481, 65027, 160950,
    206425, 175596, 306101, 236097, 191616, 56310, 236624, 250302, 120653, 131841, 82407, 56810,
    251726, 92129, 2017, 295140, 163494, 121092, 105056, 57148, 56623, 57165, 121997, 85627,
    92332, 78292, 122929, 252918, 251080, 89789, 192164, 260778, 66846, 58278, 143368, 80735,
    267576, 36061, 226604, 152234, 36443, 41932, 123148, 43678, 172845, 211402, 156482, 200974,
    115530, 13966, 177487, 203713, 53523, 276469, 247234, 78933, 186311, 275404, 182152, 94549,
    276224, 362975, 268193, 364103, 310942, 6257, 128792, 88612, 242433, 239105, 189526, 283428,
    326704, 343242, 278230, 221701, 273980, 18936, 282678, 269299, 19978, 214765, 277616, 146362,
    310349, 229490, 292737, 203089, 359772, 250129, 248866, 358282, 341863]
private theorem eq63 : m62 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -8, 3) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [126978, 40789, 48196, 52744, 34797, 127003, 37649, 246899, 9172, 160461, 242810, 35297, 169970,
    524, 318459, 146, 262, 86786, 85303, 31265, 102389, 111986, 113830, 242955, 134916, 10256,
    23403, 91835, 251513, 103444, 28431, 104487, 10478, 914, 83382, 252612, 176436, 38988, 1108,
    64284, 127404, 51706, 55741, 55749, 101117, 50283, 64023, 35829, 164730, 28767, 11147, 119077,
    43123, 172892, 297682, 216146, 122283, 105439, 105633, 177097, 170892, 51651, 100801, 114341,
    35604, 183524, 51012, 64195, 23684, 37627, 1312, 155481, 65027, 28793, 160950, 206425, 326510,
    54074, 293947, 220005, 306101, 209240, 236097, 127765, 176769, 131841, 261295, 30386, 65942,
    261642, 163494, 129628, 56623, 112409, 12008, 35976, 36006, 56662, 48712, 92332, 78292,
    192273, 122929, 260778, 4496, 58278, 110115, 181761, 77589, 215987, 29303, 28659, 172845,
    123204, 185399, 67301, 41949, 132540, 13966, 177487, 162438, 160689, 53523, 186311, 285470,
    272499, 236031, 259329, 149534, 364103, 327205, 208432, 268256, 274653, 242433, 326704,
    338797, 221701, 158039, 72385, 18936, 141463, 335880, 269299, 19978, 26912, 97157, 73768,
    146362, 231099, 310349, 229490, 349208, 274713, 111492, 248866]
private theorem eq64 : m62 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -8, 1) (1, 0, 1) c64
  = m64 := by decide +kernel
private theorem sp64 : fastSparse 20 30 m64 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c65 : List Nat := [9057]
private theorem eq65 : m62 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, -8, 1) (1, 0, 1) c65
  = m65 := by decide +kernel
private theorem sp65 : fastSparse 20 30 m65 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat := [9057]
private theorem eq66 : m62 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, -8, 3) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat := [9057]
private theorem eq67 : m56 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, -4, 1) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat := [9057]
private theorem eq68 : m56 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, -4, 3) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R09.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,-8,7) (1,0,1) R09.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,-8,5) (1,0,1) R09.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,-8,5) (1,0,1) R09.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,-8,7) (1,0,1) R09.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,-4,3) (1,0,1) R09.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,-8,3) (1,0,1) R09.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,-8,1) (1,0,1) R09.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,-8,1) (1,0,1) R09.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,-8,3) (1,0,1) R09.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,-4,1) (1,0,1) R09.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,-8,3) (1,0,1) R09.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,-8,1) (1,0,1) R09.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,-8,1) (1,0,1) R09.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,-8,3) (1,0,1) R09.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,-4,1) (1,0,1) R09.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,-8,7) (1,0,1) R09.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,-8,5) (1,0,1) R09.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,-8,5) (1,0,1) R09.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,-8,7) (1,0,1) R09.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,-4,3) (1,0,1) R09.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,-2,1) (1,0,1) R09.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,-8,-1) (1,0,1) R09.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,-8,-3) (1,0,1) R09.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,-8,-3) (1,0,1) R09.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,-8,-1) (1,0,1) R09.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,-4,-1) (1,0,1) R09.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,-8,-5) (1,0,1) R09.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,-8,-7) (1,0,1) R09.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,-8,-7) (1,0,1) R09.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,-8,-5) (1,0,1) R09.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,-4,-3) (1,0,1) R09.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,-8,-5) (1,0,1) R09.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,-8,-7) (1,0,1) R09.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,-8,-7) (1,0,1) R09.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,-8,-5) (1,0,1) R09.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,-4,-3) (1,0,1) R09.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,-8,-1) (1,0,1) R09.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,-8,-3) (1,0,1) R09.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,-8,-3) (1,0,1) R09.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,-8,-1) (1,0,1) R09.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,-4,-1) (1,0,1) R09.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,-2,-1) (1,0,1) R09.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,-8,-1) (1,0,1) R09.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,-8,-3) (1,0,1) R09.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,-8,-3) (1,0,1) R09.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,-8,-1) (1,0,1) R09.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,-4,-1) (1,0,1) R09.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,-8,-5) (1,0,1) R09.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,-8,-7) (1,0,1) R09.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,-8,-7) (1,0,1) R09.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,-8,-5) (1,0,1) R09.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,-4,-3) (1,0,1) R09.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,-4,-3) (1,0,1) R09.union m43 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq54
    sp54
private theorem done55 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,-4,-1) (1,0,1) R09.union m43 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq55
    sp55
private theorem done43 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,-2,-1) (1,0,1) R09.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done58 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,-8,7) (1,0,1) R09.union m57 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq58
    sp58
private theorem done59 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,-8,5) (1,0,1) R09.union m57 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq59
    sp59
private theorem done60 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,-8,5) (1,0,1) R09.union m57 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,-8,7) (1,0,1) R09.union m57 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq61
    sp61
private theorem done57 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,-4,3) (1,0,1) R09.union m56 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq57 done58 done59
    done60 done61
private theorem done63 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,-8,3) (1,0,1) R09.union m62 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq63
    sp63
private theorem done64 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,-8,1) (1,0,1) R09.union m62 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq64
    sp64
private theorem done65 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,-8,1) (1,0,1) R09.union m62 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq65
    sp65
private theorem done66 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,-8,3) (1,0,1) R09.union m62 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq66
    sp66
private theorem done62 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,-4,1) (1,0,1) R09.union m56 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq62 done63 done64
    done65 done66
private theorem done67 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,-4,1) (1,0,1) R09.union m56 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,-4,3) (1,0,1) R09.union m56 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq68
    sp68
private theorem done56 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,-2,1) (1,0,1) R09.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq56 done57 done62
    done67 done68
private theorem done0 : Certified 19 29 dirs19 dirs29 (4,1,2) (0,-1,0) (1,0,1) R09.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 19 29 dirs19 dirs29 (4,1,2) (0,-1,0) (1,0,1) R09.union 0 :=
  done0

end Sun273568.Quad.Geo6.R09.NegY
