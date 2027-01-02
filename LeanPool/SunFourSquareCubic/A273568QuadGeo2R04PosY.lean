/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R04Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R04Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R04.PosY
/-- Packed bitset 0 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask0 : Nat := sunMask% [
  "f040f0fffffff888f8fffffff888fff500fff002f2f676f6fffffff000f0fffffffcccfcf222f2f040fffa",
  "22ffff1bf1f644f4ff54f4g108/8040f888f8ffffffffafa6fa8816f88400ffa002fae666fea200f98042f",
  "88208f8afaafaa222fa8880ffffffff8f08f8g12/0cf6f6889eff0a14f2ffa6f20804f28c04ffa806f2fe6",
  "6f6fc04f32a8cfff88cf2888cfa2af6f20814ff1f0fff0f0ff29816ff8804f2g111/2f2fefefaf6f2f3fff",
  "2f2fff2f3f6f2fff6fff3f6f7f6f7f3fbfefafaf7fffbfefffaf6f2fafefafffef2fffffbf2f6f2f2f6f2f",
  "2004ff4889cfdf000ff6f22f60804f48f00ffe012f66fe6f6e000f40000f40008f59b99fd6222f60100ff2",
  "a32ff0f08ffd121f48002f400c2f08cdaf80082ff2f22f20802f09513ff60ffff7777f7af02f00002f8fff",
  "fffbfbbfb6666f70022ff1913ff0f1af09002f09113f1005ff088d8f88060f06f63f24cf4f484f2ff2052f",
  "366e6f6a040f0g12/88c8f96666f61171ff2c4fff0f48f0fc54f48640f0f848f2aabafa0f00f32f22ff0c0",
  "8f28401ff2206f3g12/0000f222fbf6f8c8fa2222f20001g14/d444f6a000fa004ff088f8f8898cff2f22f",
  "20a00f28f00ff2002f26666f6a000f00400f00408f08888g14/0f00ff8f88f89020f08004f0cfccf88f9cf",
  "99fddf9ffffff8f8df88ffcffffffffefeefeafcff8ffeefcffccfd9f8df8ffffffff8eff8f8cff8f8ef89",
  "fbdff8f8cfa0a44f08a9cf80204f02fa6f2fa04f0f604ff2206f26666f6ffffff0204f0220cf08ffcf8fff",
  "ffff324ff2a04ffffffff9f1dff8286f01640f0ffffff10f0f07f66f61904f09410ff3002f277e6f6b008f",
  "01001f43009f09888f83222f21000ff3b22ff1f39f19000f0f0f0f01f51f18f9ff88f98f8g12/8f04ff2f0",
  "2f36f76f6af00f00f81f00ff8f08f88f82fa2f20f00ff2f04ff0f08f09f11f98fc0ff085fff8f98f80810f",
  "0ffffff0af2f48d10ff2c12f26e76f6ba90f0aabafa0818f48998f82f32f28810ff0810ff8f18ff9a10f0f",
  "818f02042f0a898ff300ff02f22f2280ff1ff08ff6546f66666f6a262f2ffffff6208f0f888f82622fafff",
  "fff2800ff2ff8f4b8f8f8f111f1f840f0f898fcfa08f0ff22faf820fffc4cfff806g15/802fff8f8f0fcfc",
  "fffa22f2ff51fff820fffffffffc80f0f8f8f20040f0f898f80000f03f22f2g18/e66ff6a002f01113f188",
  "88f88c88f82622f3101fff1a00ff8f08f09000f48f00f08440f08c98f88400f8afaafffc00f88f00ffffff",
  "ff7666fffc88f804f0f00c18f28ff8fa2622f20400fffc00ff0f28f0ffffff8400f10044f088fcf80014f0",
  "2f26f32a66f2f404ff20f6f26666f7a005f0f004f4205cf0aaeffa2226f24884ff88fdff0f0cf090fff088",
  "0ff4g114/8a99fc2a2af22f2fff2a2bff8428ff210ff2666ef7e44cf4444eff0008f1fffffff22bf24608f",
  "f0808ffffccf4b22ef2c5ccf40f40f28f98faff40f22ff2f20f0af29f01ff2f0ff2ffeefeffffff4f2ff32",
  "f2af28f88fa2f22f2ff00ff0f02ff1f28ff9f08f29f11f3"]

/-- Packed bitset 1 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask1 : Nat := sunMask% [
  "f040f0fffffff888f8fffffff888fff500fff002f2f676f6fffffff000f0fffffffcccfcf222f2f000fffa",
  "22ffff1bf1f644f4ff54f4g108/8040f888f8ffffffffaf22fa8812f88400ffa002fae666fea200f98002f",
  "88208f8afaafaa222fa8000ffffffff8f08f8g12/08f6f2889efb0a14f2ff26f20804f28c04ff2806f2fe6",
  "6f6f804f32a04fff80cf2888cfa2af6f20814ff1f0fff0f0ff29816ff8804f2g111/2f2fefafaf6f2f3fff",
  "2f2fff2f3f6f2fff6fff3f6f7f6f7f3f3fefafaf7fff3fefffaf6f2f2fefafffef2fffffbf2f6f2f2f6f2f",
  "2004ff48898fdf000ff2f22f60800f48f00ff2012f66f66f6a000f40000f40008f59b99fd2222f60100ff2",
  "a32ff0f08ff9121f48002f40042f0889af80002ff2f22f20802f09513ff20ffff7777f7af02f00002f0fff",
  "fffbfbbfb6666f70022ff1913ff0f1af09002f09113f1005ff088d8f80060f02f63f24cf4f484f2ff2052f",
  "36666f6a040f0g12/88c8f96666f61171ff284fff0f48f0f454f48240f0f040f2aabafa0f00f32f22ff080",
  "0f28401ff2202f3g12/0000f222fbf2f888fa2222f20001g14/d444f6a000f2004ff088f8f88988ff2f22f",
  "20a00f28f00ff2002f26666f6a000f00000f00008f08888g14/0f00ff8f88f89020f08000f08fccf88f9cf",
  "99f9df9ffffff8f8df88ffcffffffffefeefeaf8ff8ffeefcffccfd9f8df8ffffffff8eff8f8cff8f8ef89",
  "fbdff8f8cfa0244f08a9cf80204f02f26f2fa04f0f604ff2206f26666f6ffffff0204f0220cf08bfcf8fff",
  "ffff324ff2a04ffffffff9f15ff8206f01240f0ffffff10f0f07f66f61900f09410ff3002f27766f6b000f",
  "01001f03009f09888f83222f21000ff3b22ff1f39f19000f0f0f0f01f51f18f9ff88f98f8g12/8f00ff2f0",
  "2f36f76f6af00f00f01f00ff8f08f88f82f22f20f00ff2f00ff0f08f09f11f18f00ff085fff8f98f80810f",
  "0ffffff0af2f08d10ff2812f26e76f6ba10f0aabafa0818f08998f82f32f20810ff0810ff0f18ff9a10f0f",
  "810f02042f0a898ff300ff02f22f2280ff1bf00ff6546f66666f6a222f2ffffff2208f0f888f82222f2fff",
  "fff2800ff2ff8f0b8f8f8f111f1f840f0f898f8fa00f0ff22f2f820fffc44fff802g15/802fff8f8f0fcfc",
  "fffa22f2ff11fff820fffffffff800f0f8f0f20040f0f898f80000f03f22f2g18/666ff6a002f01113f188",
  "88f88888f82222f3101fff1a00ff0f08f09000f48f00f00440f08c98f80400f0afaafffc00f08f00ffffff",
  "ff7666fffc88f804f0f00418f28ff8fa2622f20400fffc00ff0f28f0ffffff8400f10044f088fcf80014f0",
  "2f26f32a26f2f404ff20f6f26666f7a005f0f004f0201cf0aaaffa2226f20004ff88fdff0f0cf090fff080",
  "0ff4g114/8a99f8222af22f2fff2a2bff8428ff210ff2666ef7e44cf4444eff0008f1fffffff22bf20208f",
  "f0808ffff4cf4b22af2c54cf40f40f28f98faff00f22ff2f20f02f29f01ff2f0ff2ffeefeffffff0f2ff32",
  "f2af28f88fa2f22f2ff00ff0f02ff1f28ff9f00f29f11f3"]

/-- Packed bitset 2 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask2 : Nat := sunMask% [
  "g26/aaffffceg11/efeg20/eefeg15/bffff9ffbffcefffffeg221/7g22/e7feffe5g11/7feffeffffffdf",
  "fffefffffedfefff7fag17/bfff7fffffdg113/6f7g27/6g13/6fffffffffefeg11/efff6feg17/7g42/9f",
  "ccffffffff7ffff7efccfdg15/dfdg20/dbffdfeffffffbf4fff7f7g18/2fa3feg17/7efeffeg20/e7f7g1",
  "2/5fdff59ffffffffbf1g30/aff2ffffffff7ff6g20/efeeffffe6feg12/3ffbf7fff6g13/7g18/6fffffc",
  "g25/dfff6g35/dfdg33/bfaafe8f8g12/efeeffdfcff99f98fcfffcffcg14/affaffdffdfdbfaefffffdfd",
  "fffeg20/afcdfc8ffcffffffffefffffffcffcffffffffefffdfeffcg12/affeffffffff9fbdfffffefaff",
  "fff7g20/affeg12/effffeg12/2f8fffcffffdg24/9f9ffffffffdfffff7g20/9ffddf9fffffffff7ffff6",
  "ffeffeff9ff4ff8ffffffffcffaff6g14/bff5ffaffffffff4fff7f7g26/cg12/6ffffeeg17/cfeffe6f6g",
  "20/d5fffffcg31/eeg11/eg16/eg17/6ffffffeg22/6g29/dg12/effffeeffefeffffffeffffffffcfffff",
  "efaffffffeffeffbffbffbffcg64/bg50/bg134/dffdg20/dffdfffffdffdg27/dffffdg39/eg17/eg11/7",
  "g17/eg17/dg154/b9g40/bbfbfffffffffbffffddfdffbffffffdfdfff7f7g18/ef8bfedfcg14/efffffff",
  "fbff36fafffefeffeffb3f7ffffffeffbff5fb9ffdfdffffff9f3"]

/-- Packed bitset 3 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask3 : Nat := sunMask% [
  "g95/bg257/eg17/eg29/ag17/bg125/7g27/7g13/eg27/7g19/7g42/bffdg14/efddfdg38/dbffffeg12/7",
  "f7g18/6ffffeg23/eg20/e7f7g14/dffddg41/ag43/effeg12/bffbg19/7g18/7g35/7g35/dfdg35/affe8",
  "g16/eeffffdg30/bffbffdffffdffag33/afcdfc8ffdffffffffefffffffcffcffffffffeg21/ag11/dfbd",
  "g13/7g20/ag15/effffeg12/7f9g33/df9g35/9ffddg19/effefffffdffag11/affeg20/ag12/7f7g44/eg",
  "23/e7f7g60/eg11/eg34/7g78/effffeffffffeg16/ag12/bffbffbg253/dffdg20/dffdfffffdg297/9g4",
  "0/bffbfffffffffbffffddfdg38/dfffdg28/3g27/bffdff9ffdfdfffffffff"]

/-- Packed bitset 4 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask4 : Nat := sunMask% [
  "g27/eg17/efeg39/bg11/efffffeg295/bg143/7g41/6g27/6g74/7ffffffffdg41/bg13/cfff7f7g18/6f",
  "f7feg23/eg21/7f7g18/dg10/5g42/7ff6g29/6feg12/3ffbfffff6g227/eg20/effdfcg12/eg10/eg30/a",
  "g14/dfffffefefffff7g36/effffeg12/7g35/9g10/dg111/7f7g45/eg23/7f6g21/5g50/eg34/6g29/6g4",
  "8/effefeffffffeg14/efaffffffeffeffbffbffbg256/dg29/dg30/dg44/eg17/eg29/eg17/dg199/bg15",
  "/dg11/dfdg24/effffeg17/eg11/3eg14/3ffffffffeffbffdff9ffdffffffffdff"]

/-- Packed bitset 5 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask5 : Nat := sunMask% [
  "g33/eg53/bfffffffbfffeg227/7g23/7fffff7g41/7g143/6f7g27/6g23/eg17/6g19/7g42/bffdg14/ef",
  "fcg41/bg11/bfdfff7f7g42/eg26/7f7g12/dffff5dffffffffbf1g33/3g41/7g14/3ffff7g17/7g18/7ff",
  "fffdg65/dg122/eg20/afffffaffcffffffffeg41/affeffffffff9ffdg13/7g90/dg10/dg29/dg29/dg51",
  "/7f7g69/6f7g107/7g29/7g42/efffffeffeg23/efbg12/bffbffbffcg115/bg137/dg29/dg297/9g41/bf",
  "bfffffffffbfffffdfdg11/dg27/bffdg28/3g27/bffdff9ffdffffffffbf3"]

/-- Packed bitset 6 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask6 : Nat := sunMask% [
  "g33/eg53/bg11/eg227/7g23/7fffff5g23/dg11/dg149/6f7g27/6g41/6g19/7g45/cg14/effdg17/dfdg",
  "21/bg17/7f7g42/eg26/7f7g12/dffffddg101/bg22/7g18/6g71/dg62/dfffff9fdffffffdffdg14/bffb",
  "ffffffffbffeg11/eg20/affffffffcffffffffeg23/dffffdg12/ag11/9ffdg74/dffffdg24/dg40/dg29",
  "/dg11/dg23/dg15/7f7g69/6f7g72/eg41/eg65/efffffeffeg23/eg14/bffbffbffcg253/dg29/dg297/9",
  "g41/bg11/bfffffdfdg15/7f7g53/7g27/bff5ff9ffdg11/"]

/-- Packed bitset 7 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask7 : Nat := sunMask% [
  "fffdg11/dfbfffffffffcg17/efeg39/eg11/cfffffcfeg233/bg23/bg35/bg141/6f7fffffffffeg25/7f",
  "ff7f6fffffffffefeg15/6fefffffffffeg13/7fffff7fffffdfffffffff1ffffffff7ff6feg11/e6ff6fe",
  "effefeg30/affaff8ff8fffffbfefff6fcfff6f7fffffffffeffffffff6ff6f6g15/7ffaffefefffffag12",
  "/eff6f7ffffffbfffff8ffaff9ffaf8fff7f3g12/aff2f2ffffff6ff6f6fffffffff2f37ff6ffaffefeg18",
  "/6ff6feg12/affefffffff6fff6fafffdf7ffffff9ff9fbffffff7ffdf7g11/bg15/9fb3ffbg32/dffdf7f",
  "ffdfbg111/effffffffbg11/cffdfcg12/effeffbffffefffefefffeg20/affeffffffff9ffdfffffcfeff",
  "f7f5ffffff4ff6fafffffffffeg11/6f26ff6f6g36/effeffffffff9ffffffff7f9g111/7f7ffffffeffcf",
  "eg21/6f7effff6effefffffff64ffcffffffff6ff6f6ffffffeg11/dffdfdg18/effffeg23/2eg16/bbg11",
  "/affff2g12/afffffbg10/6fffef5g23/5fffffffffef76ffff7affeffffffffeff8ffffffff2ffafbffff",
  "ffefffffaffaffbff8fdg11/dg11/3g59/3g23/1fffff3g111/efdffffffdff7fdfffffffff6fdg12/7ff7",
  "fffffefefff6f66ffeffffffff6ffff6fffffffffeffcffeg11/6fffffcfdfffffffff4f0fffffffffef6f",
  "ffffffff6fafffefffffffefff4f6g15/ef2g15/cfffffffcfffff4g123/bfbg45/9g11/bfbg15/dffffff",
  "fbfffdfdfff5f7fffffffff1f6ffffffcffff6g11/2fffffeg11/3ag11/aff3g11/bff9ff9ffdffff6fff5",
  "f3"]

/-- Packed bitset 8 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask8 : Nat := sunMask% [
  "g17/bfffffffffeg17/eg53/efffffeg259/bg35/bg141/6g41/7g11/eg17/6g74/7ffffffffefeg36/9ff",
  "ag13/dfff7f7g18/6ff7f6g15/7fffffffeg21/7f7g18/dffffffff7f7g12/affffaffffff6ff6f6ffffff",
  "fff7f77ff6g29/6feg12/bffeg41/dg29/dg41/dfffffdg113/effffffffbg11/effdfcg12/eg10/efffff",
  "ffffeg20/bg14/dfffffefffffff7g11/bg23/36ffff7g48/9g10/dg111/7f7g11/eg21/ef7fffffffffef",
  "ffffff7fffeg11/7f6g21/dg20/effffeg24/eg17/bg16/3g18/bg10/7g39/eg20/effeg11/afbg12/bffa",
  "ffbffcg25/bg89/bg125/dg11/dg95/0g11/7fffffffff6fffffeg29/efag29/5g125/bg45/bg13/bg15/d",
  "g11/dfdfff7f7g18/effff6g29/3ag14/3g14/9ff9ffdffffffff5f3"]

/-- Packed bitset 9 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask9 : Nat := sunMask% [
  "g17/bg347/bg249/7g74/7g47/9g14/7fffff7f7g47/eg21/7f7g18/dffffdfff7f7g12/affff2ffffff6f",
  "f7f6fffffffff7f77fffffaffffeg21/7feg12/bg10/7fff7fbg12/bffbfbffffff7ffff7g11/bg15/bff3",
  "ffbg43/bg120/bg16/dg18/bg62/7f7ffffff5ff7fbg21/7f26ffff7g48/bffffffff7fbg111/7f7g69/7f",
  "7g23/dg66/bg16/3g12/bfffffbg10/7g60/eg14/bfbg12/bffbffbffbg25/3g83/1fffff3g161/eg23/eg",
  "47/0g11/7g11/ag35/ag23/dfffff5g240/cffffeg45/bg17/bffdg10/b"]

/-- Packed bitset 10 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask10 : Nat := sunMask% [
  "g17/bfffffffffeg17/eg41/eg277/bg177/7g11/eg59/6g11/eg35/7ffffffff7ff6g14/6ffefffffeg32",
  "/bffeff8ffeg11/6g17/eg35/eg20/effeffffffffbg11/dffbf9g18/bffbf3ffffff7ffff7g11/37fffff",
  "bg23/7g17/bg10/7fffffbg17/bffffff7ffff7g11/bg17/bg41/7fffffbg120/bg11/effffdg12/effeg1",
  "7/eg20/bffeg17/efffff7f7ffffffdffffbg21/7f37g53/bffffffff7fbg111/7f7g41/7g11/7g12/7fff",
  "f7g107/7g29/7fffff7g23/5fffffffffef77fffffaffeg11/affffffffaffafbg12/affeffbffbfdg23/3",
  "g59/3g23/1fffff3g120/dff7g11/7g14/7g29/7ffff7g12/dg14/7g19/1g11/7g11/bg17/7g17/3g23/df",
  "ffff5g240/cg34/bg12/affbg20/dg10/b"]

/-- Packed bitset 11 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask11 : Nat := sunMask% [
  "g27/eg17/eg53/efffffeg259/bg35/bg141/6f7g39/7f7fffffffffeg17/6g11/eg62/7fffffeg35/ag26",
  "/7f7g39/7ffag26/7f7g12/dfffffdffffffff7f3g39/6f37ff6g29/6g14/bg22/7g18/7ffff7g11/bg17/",
  "bg47/bg111/eg20/eg17/efffffbg35/affeffffffff9ffdfffffefffffff7g35/3eg53/bg10/dg111/7f7",
  "g33/6f7fffff7fffefffffff7g15/6f7g71/7g35/7g29/7fffff7g23/5fffffffffeff6fffffaffeg23/af",
  "bffffffefffffbffbffbffcg115/bg137/dg60/dg46/7g11/bg17/7g17/bg29/5g183/bfbg15/dg11/dfdf",
  "ff7f7g18/effff7g11/3g17/3g33/9ffdffffffff5f3"]

/-- Packed bitset 12 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask12 : Nat := sunMask% [
  "fffag21/bfag11/afbfffeg11/afbg13/bfafff9fffffffafffffbfbg231/6f7fbfeg11/7g17/6f3fff6f7",
  "fff6f7fbfeg15/bf6f3fbg15/bfffffffbf7g113/2f7g15/2fffff2f3g11/3fff7f7fff7fbfffafbf7g11/",
  "7f2fbfffffffffafffffbfffffffbf7f7fff7ffff8g11/6fffff79g11/dffff7fffffe1ffff5dfffff9g16",
  "/11ffffabg11/bffff81fffff7f3f7cdfbfdffffff2ff3g14/6dffff7ff7ffaff7f34dg16/6ff7f701ffff",
  "bbffffcffffdfbfbfffffffff7fff7cdfdfdffffff6ffbff6dfdf5ffffff2ffbf367fff7a1fdfbg18/67ff",
  "ff91g10/8ffdfbfdfffd87fff1fffff7g12/6fffffedfff3ffffffeffffbg12/49fffbf3g11/7fff741g16",
  "/ddfffff9fffbg111/eff8ffffdg12/effffbg12/eg10/bfffefffffeg20/affeff9ffff99ffdff8ffdfbf",
  "ffff78bfffdffffff6ffffffbfff5ffffff2ffff367g17/3g17/3fffffbg10/bfffff9ffff3g111/7f7g30",
  "/7ff6f77ffff7fff6f77ffff7fffeg11/6f7g15/eg11/7ffffffffbffag26/3ff2f77ff6f7bbf6fbfbfafb",
  "fffaffffffffbff2f3fffffffffeffffffffbbfbfbfbfff7fffaffbff9ffffffff2ff3ff6ffff3ffffff6f",
  "f6ff6fffffaff6f7fffffffff8ffffffffaffafbffffffaffaffaff8fdbff9fdfff5g219/7f7f7g21/7fdg",
  "12/77f7ffffffff5ff7f7g12/37fff737g10/9ffffdffffff97f7fff7fff7fbfffdg13/bfff3g11/bf7fff",
  "ff7fff3fbfff7f3g11/3fff3fbg15/9fffffdfbfff5g115/bfbg15/bfbfffffffffdfff3f7fff7f5fdf7fd",
  "g17/3fbf3f7fffffbfbfffffdfdfbfffbf5fdf5fff2ffcff8ffffffff6ff2ffeffaffffffff6ffffffffef",
  "fffffff4ffffffffag29/8ffdfffffdff5ff"]

/-- Packed bitset 13 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask13 : Nat := sunMask% [
  "fffeg23/eg17/eg49/bg231/7g41/7g29/7g29/7g113/ef7g51/eg17/eg11/eg68/eg35/ag26/7f7g39/7f",
  "faffffbg21/7f7ffffffbfffffdg56/bf37g47/bg16/bfffff7g18/effff7g11/bg17/bg36/dg10/bg111/",
  "eg20/eg17/eg14/eg26/affeffffffffdffdg13/7g35/3g177/7f7g33/6f7g33/6f7g71/7g65/7fffeg25/",
  "7fffffffffeff6fffffaffeg23/afbg12/bffbfffffdg227/7f7g23/dg12/7ff7g11/7f7g17/7g27/7g31/",
  "7g23/bfffff7g17/3g17/9g11/5g135/bg47/bfbfffffffffbfffffdfdg11/dfff7g20/effbg65/9ffdfff",
  "fffff7ff"]

/-- Packed bitset 14 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask14 : Nat := sunMask% [
  "g27/eg17/eg13/bg305/bfff7g29/7g29/7g113/7g23/6g17/7g29/6g56/7g17/7g41/ag26/7g41/7g26/6",
  "ff7f7ffffffbg14/bg13/7g21/df5fffffffffbf3fffffffffdg49/dfffff9fffff7g23/7g11/bg17/bg36",
  "/dg10/bg132/eg17/eg20/eg20/ag11/9ffdfffffdfffffff7g35/37g64/bg257/7ffffffbg10/bg12/bff",
  "ff3g18/bffffbfffff7g39/eff6fffffaffeg11/8ffffffffaffafbffffffefffffaffeffbff9fdg225/7f",
  "7g21/7fdg12/7ff7g26/3ffff7g12/9g14/7fffffff7g23/7g11/bg17/7g41/dfffff5g240/effbg65/dff",
  "dffffffffdff"]

/-- Packed bitset 15 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask15 : Nat := sunMask% [
  "g25/bfeg51/9g15/bg235/bg37/7g33/bg25/7g131/afffffeg29/bfff7g41/7fffff7ffff8g17/7bg22/e",
  "3ffff5g23/1fffffag12/bffff8ffffff7g16/2g17/6g11/affffb5dg22/21ffffbg28/7fffffdg13/dfff",
  "5g11/bf7fffffbfffbg25/3g15/bfdfffdf7fff1fffff7g18/edfffbg11/bg12/ddg22/ebg16/ddfffffdf",
  "ffbg114/8ffffdg12/eg59/afffff9ffffd9fffff8g10/7dffffdg13/bfffdffffff7ffff3g37/7g22/dg2",
  "27/bffag29/2f7fff7fffbfffbfbfbfffffag32/bbfbfbfffff7ffffffbff9ffffffff2ff3g14/6ff6ff7f",
  "ffffag14/cg20/afffffaffeffbff9fdg227/7g23/dg12/7ff7ffffffffdg23/bg23/9ff7fff7fff7fbfff",
  "dg13/bfff3g11/bfffffff7fffffffff7f7g17/bg15/9fffffdfffffdg225/8g11/afffffeg35/ag29/cg1",
  "4/"]

/-- Packed bitset 16 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask16 : Nat := sunMask% [
  "fffag23/ag11/afbg15/ag17/ag19/bg273/7g29/7g29/7g113/bf7g21/bf3g23/bfffbg17/bfbg54/7g23",
  "/efffffdg23/1fffffag17/8ffffffff3f7g12/2ff3g26/affffb4g20/7f77fffffbfffffdffffdg125/7g",
  "12/6fffffeffffbg11/bg12/cg22/77g17/dg10/bg111/eg20/effffbg23/bfffeg26/afffff9ffff9dffd",
  "ff8g34/dg11/7g177/7f7g33/6f7g33/6f7g27/7g41/6f7fff7g11/eg17/6g31/7fffag14/2ff3ff6ffff3",
  "fffffffff6ff7fffffag26/afbg12/bffdfdg231/7f7g23/dg12/7ff7g32/3g11/bg11/9ff7fffffff7g23",
  "/3g23/bfffff7g17/3g17/9g11/dg135/bg13/3g33/bfbg15/dfdg11/dg108/"]

/-- Packed bitset 17 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask17 : Nat := sunMask% [
  "fff2g23/afffffefffff2fffff6f7g27/2g11/3fffffff3fffefffff7g221/7g20/3f77ffbf7fffff7ffff",
  "f77ffffffff7g11/bffffffff7ff7f7fffbfffff3f7fffbfffffff77g113/af7g15/af3fffffffffeg13/7",
  "fffffbfffag13/bfffafbfffffffffbfffffbf3fffffffffbg22/3af7ff0cff9f0affff1ffffffff7ef9cf",
  "f8ffafd1f0fff9fbdfdffffff5f3g11/1bffdfadff8f8bf52ff3f7g12/2f33f3g20/7ff7af8ffb4g19/67f",
  "75f3fff1ff3ff5ffff5dfffff9f13f1g18/7f73f3g14/53ff7ff7f7g18/bfdbfbff77ff7f7fff3fffff3f7",
  "ff7ffddffbf53fbfffff7g12/6f3fff6fbfffcfffffff9g20/77fffffffdffbffffff7f3g15/dfdfffff9f",
  "fbag23/effeff8faaffff8affffeeffef8cfb9ff9fd9f9fff9ff9g14/8ff8ffdffdfdbffeffcf8ffbeffeg",
  "20/afefffaffeffffffffefefffaffffbfffffdffefff9fbff9ffffffff9fff8ffcff9f9ff99fbdff8f8ff",
  "f7g17/6fbff3ff8g11/ag23/9fffdffff9ffffffffbg15/df9fffef8ffdfff7g16/76ffff9g11/46ffffe6",
  "ffffaefffffffdffffffffbffdffffffff3ffffff6ffff3dfdffbffffff7fdfff7f7g26/6effff66ffff76",
  "g28/e6f7g26/efffeg29/effeffff56ffef76f7ffdefffffeffdf5fffdfdffffff6ffff5fffeff6ffffddf",
  "fdfdcffff5ff52ff2g14/2f3bff6fffffff0fffff46ff6f6fffafeeffffffff7f6fffff9bf9ffaafbg12/b",
  "ff9f5bffcg11/bg16/33ffff33ffff7fffffb7g17/bg16/3fffff7g18/dfffffbfbg111/7f7g20/dg15/7f",
  "f7ffffdfff7ff7f77f7g11/77ff7f7ffffff7ff7f7ff7ffffffff57f7g240/3f3fffbf3bffff1fff7f7ff7",
  "ffffff7g19/3bf3ff7fffbff9ffffddf5ffffffffdff5g108/"]

/-- Packed bitset 18 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask18 : Nat := sunMask% [
  "fff3g83/bfffffff7g449/7g17/7fffffffffeg41/eg19/7g35/7fffcfffffeg17/dg17/dfdg21/bg17/3f",
  "7g12/3g56/7f7g143/7g12/7fffffeg34/7g36/dg62/dfffffffdfffffffff9g17/bg11/eg11/eg20/afff",
  "fffffeffffffffeg23/9ffffdg12/affeffffffff9ffdg26/7ffff7g42/dffffdg24/dg70/dg11/dg39/7f",
  "7g69/6f7g72/eg68/bg14/3g23/eg26/bfdg18/bffbffbffeg227/7f7g51/7f7g15/7g281/bg41/bg11/bf",
  "ffffdfdg120/"]

/-- Packed bitset 19 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask19 : Nat := sunMask% [
  "fffag23/afffffefffffafffffeg41/bfffffffbfffeg227/7g23/7g17/7g29/7g29/7g113/ef7g15/eg11",
  "/eg13/7fffffffffeg17/eg55/7g23/7eg29/7g28/5fff3f7g12/2ffbf3g24/eg26/7f7g12/dffffddffff",
  "ffff3f1g18/7ffbf3g15/3ff7ff7g29/7ff7g11/bg14/3fbfffff7g12/6fffffeg53/7g17/dg122/eg20/a",
  "ffffffffeffffffffeg41/affeffffffffdffdg26/6ffff3g83/dg59/dg51/7f7g33/6g35/6f7g72/eg41/",
  "eg22/7fffag14/2g23/6fffffeffeg23/afbg12/bffbfffffcg115/bg111/7f7g36/7ff7g11/7f7g15/7ff",
  "7g26/7g251/bg41/bfbfffffffffbfffffdfdg11/dg108/"]

/-- Packed bitset 20 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask20 : Nat := sunMask% [
  "fff3g23/bg47/3g275/7g17/7g29/7g29/7g115/7g41/7fffffffffbg17/bg17/bg11/bg25/7g23/7effff",
  "f8ffffdffffff9ffffdffffff5g23/cffff53ff3f7g12/3ff3f7g24/bg26/7f75fffffbfffffdffffdg125",
  "/7g12/6g59/7g17/dg119/effeg20/affffffffeffffffffefffffag10/dffffff9ffffdg12/ag11/dffdf",
  "f8fffff7g65/dffffdg35/dfff7g17/6g23/6g25/dg21/dg17/7f7g69/7f7g30/eg41/effff7g59/73ffag",
  "14/2ffbff6g17/6fffffag20/bfdfffbg14/bff9fdfffeg227/7f7g36/7ff7g11/7f7g15/7ff7g26/7g251",
  "/bg13/7g27/bf7g15/dfdg11/dg108/"]

/-- Packed bitset 21 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask21 : Nat := sunMask% [
  "fff3g23/bg47/3g11/3g260/3f7fffff7g51/bfffffbg130/7g27/eg53/bfffffbg37/7ff0fffff0g17/dg",
  "20/dg20/bfffffag12/3f7g14/7g54/7f7g143/7g12/7f7g38/7g36/dfdg41/ag11/eeffffdffffffffdff",
  "fffffff9g17/dg11/effffffffeffeg20/afeffffffeffffffffefeg14/dffefff9fbffdg12/8ffcffffff",
  "ffdffdffffffff7g17/7ffff7g42/dffffdg39/7g16/7g50/dg15/6g23/7f7g26/6g12/eg29/7f7g30/eg3",
  "2/eg11/effffdffffffeffff7g12/7g20/dfdcffffffff3ff2g14/3f3fff7fffffff0fffffffffefeg23/9",
  "bfdg18/bff9fffffeg11/bg22/77ffff7g24/bg41/dg119/7f7g20/dg23/dffffff7f7g15/7g11/7g260/b",
  "fbg48/bffffffffbff9ffffddfdg120/"]

/-- Packed bitset 22 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask22 : Nat := sunMask% [
  "88fcca88fcca8dfcff98fecfc8fcef88fecaaefefaacfccea8feeaf9fdfbfffffffffeebc8fccfaaffefaf",
  "fdee98fccf9dfddf88fdcag108/cdfcceffffffccfcdcccfcdfccfcecddfdddeefefeccfcccccfcccfdfdd",
  "g10/eefccfcccefffefeeffefccfccfffffffccfccc40f6f8dcfccc44f4de40f4dfffffff40f4c9e6f6fac",
  "4f4cc48f6c8g15/6ebc8fccaeaffff6cf5e8c8ffcf51ffff40f4c8ffffffaef2f226f2f622f2ff62f2f222",
  "f2f266f6ffffffff26f2fffffff7affafbfff2f3b2f2fa2af3ff2ef3faaffeff33fbf3aafefa01f0ef88f0",
  "ef04f0fff0f0ff40f0ff00f0ef2ff2ff0ef0ef11f1fff9f9fffff8effff3eff4f0efaafbef2cf1ef88fcef",
  "11fdff00fcff00f0cf8ff0cf04f0df00f1cf40f0efaff3ef66f2ff0ff0cf00f2cff9f9df20f9effff3fff2",
  "f2ff2af3ef2cf1ef88fccf73fbff08f4cf8ff8ccfdfcccacf8dc99f9dfcffceca9f8c8befafa8cf8ccf8f8",
  "c9fff9dbf8f8cdfffaebcffccdaafbffacffe8ffffff9ff9d9aafeea51f9d1dbf9d155f9d559f9df55fdf5",
  "51f9d1fffbf355ffd551fbf1ffffff79f9dffffff351f9d17bfbfffdf9f1d9fdff55ffd5d1fff154f4c49a",
  "f1c09ff8dcffffff50f0e010f0f0f6f6f354f0f419f0c2f9f9db32fae3fff2e3ffffff3af3ef3cf1e0fcff",
  "df55fdd5f0f5c0f1ffd3f9f3d3f5f3dff1f3dff1f3fffff3d3fffffff5f3d7fffffff9f3d3f1fbd3fff3f3",
  "f5f7d7fbf7fffdf3f3f9ffdff3fbf3fff7d30af0cf88f4c815f1dc10f0cf40f4e888f8f826f2fa8ff8cc00",
  "ffc8fdf1df20f8f9fff2eb00ffc82af3ef2ef9f8ccfccf11f9dd88ffca2ff0c0caf0c006f0d402f0effaf8",
  "e882f0d037f3f306f2cffffffffbf3f3fffffffff2e3ffffff2af3ef2ef1e08efecf33f9d502f4c2g108/1",
  "9f1d199ffd19df9dd3bf3ff5df5f599fdd93ff3f39dffd519f1d1f9ffd339f9dffff3f31ff9d13bfbff3df",
  "5f1b9ffdf19f9d119ffd115f1d999f1d915f1d5g12/99f9d9ffffff15f1d5b3f3fbf9f1d331f9ddfff3f31",
  "1f1d3ffffff3df1f999fddf9bf9df11f5d10ff0c19ff1d12ffff70ff0cf4ff0e18ff8c92ff2f30fffc50ff",
  "0d3fff3d3aff8c9fff6ef2ff2eb6ff3ef2fffe1affeff9ff9d91ff5dff9f9d1f8f8c0fff8d4fff8cffafbe",
  "3f8f8c0fefaf2fcf8cff9f9d1fdfdd7f8f8c1fffffff8fcc0fafbeffcf9e0fffccffdf9d1f8fcd088f8c88",
  "9f8e8ccf8dd89fccfdff8e8fffffffefaffaef8cc88f8c8fbfbffa8ffc9fffaef8ff8c8bbfbffacfbf888f",
  "ccf9ff9f9fafeea1ff0c4ffffff1ff0f41ff0cf5ff0e5fff0ccffffff1ff0cf1ff0d4fffddfbff8cdfff3e",
  "71ff4e4ffffff3ff5e49ffceffff9f59ff4f420ffcfecffcf24ffdf31ffdf71fffff4ffcf26ffffa4ffefa",
  "8ffcffdffdf20ffdfffffff20ffcf6affef3dg14/dff0ffcf60f5c0e8f5c2e6f7f666f7ef40f5f04ff5c0f",
  "6f7f264fdc4f8fdc8f9f5d3g10/e340f5c0fffffffef5e0dcfdcfd9fdd944fdc0g108/8ff8c8fff8c88fff",
  "dc8ff8cfcff8f89ff9f9affbfa8ff8dc8ff8c8ffffdbaffacbfffafb8fffefaffbeffff9e8fffccf9fffdd",
  "affdd8"]

/-- Packed bitset 23 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask23 : Nat := sunMask% [
  "88fcca88fcca8dfcff98fecfc8fcef88fecaaefefaacfccea8feeaf9fdfbfffffffffeeb88fccfaaffefaf",
  "fdee98fccf9dfddf88fdcag108/cdfcceffffffccfcdcccfcdfccfcecddfdddeefefeccfcccccfcccfdfdd",
  "g10/eefccfcccefffefeeffefccfccfffffffccfccc40f6f8d8f4cc44f4de40f4dfffffff40f4c966f6fa4",
  "4f4cc40f6c8g15/6ebc8fccaeaffff6cf5e8c8ffcf51ffff40f4c8ffffffaaf2f226f2f622f2ff62f2f222",
  "f2f266f6ffffffff22f2fffff7f7affafbfff2f332f2f22af3ff2ef3f2affeff33fbf3aafefa01f0ef88f0",
  "ef04f0fff0f0ff40f0ff00f0ef2ff2ff06f0ef11f1fff9f9fffff8effff3eff4f0efaafbef2cf1ef88fcef",
  "11fdff00f4ff00f0cf8ff0cf04f0df00f1cf40f0ef2ff3ef26f2ff0ff0cf00f2cff9f1df20f9effff3fff2",
  "f2ff2af3ef2cf1ef88fccf33fbff00f4cf8ff8ccfdfcccacf8dc99f9dfcffceca9f8c8befafa8cf8ccf8f8",
  "c9fff9dbf8f8cdfffaebcffccdaafbffacffe8ffffff9ff9d9aafeea51f9d1dbf9d155f9d551f9df55fdf5",
  "51f9d177fbf355ffd551fbf1ffffff71f9dffffff351f9d17bfbfffdf9f1d9fdff55ffd551fff154f4c49a",
  "f1c09ff8dcffffff50f0e010f0f0f6f6f314f0f411f0c2f9f9db32fae3fff2e3ffffff3af3ef3cf1e0fcff",
  "df55fdd5f0f5c0f1ffd3f9f3d3f5f3dff1f3dff1f3fffff3d3fffffff5f3d7fffffff9f3d3f1fbd3fff3f3",
  "f5f7d7fbf7fffdf3f3f9ffdff3fbf3fff7d302f0cf88f4c815f1dc10f0cf40f4e888f8f826f2fa8ff8cc00",
  "ffc8f9f1df20f8f9fff2eb00ffc82af3ef2ef1f8ccfccf11f9dd00ffca2ff0c08af0c006f0d402f0effaf8",
  "e802f0d037f3f306f2cffffffffbf3f3fffffffff2e3ffffff2af3ef2ef1e08efecf33f9d502f4c2g108/1",
  "9f1d199ffd19df9dd3bf3ff5df5f599fdd93ff3f31dffd519f1d1f9ffd339f9dffff3f31ff1d13bf3ff3df",
  "5f1b9ffdf19f9d119ffd111f1d199f1d115f1d5g12/99f9d9ffffff15f1d533f3f3f9f1d331f9d5fff3f31",
  "1f1d3ffffff3df1f199fddf9bf9df11f5d10ff0c19ff1d12ffff70ff0cf4ff0e18ff8c92ff2f30fffc50ff",
  "0d3fff3d3aff8c9fff6ef2ff2e32ff3ef2fffe1affeff9ff9d91ff5dff9f9d1f8f8c0fff8d4fff8cffafbe",
  "3f8f8c0fefaf2fcf8cff9f9d1fdfdd7f8f8c1fffffff8fcc0fafbeffcf9e0fffccffdf9d1f8fcd088f8c88",
  "9f8e88cf8dd89fccfdff8e8fffffffefaffaef8cc88f8c8fbfbffa8ffc9fffaef8ff8c8bbfbffacfbf888f",
  "ccf9ff9f9fafeea1ff0c4ffffff1ff0f41ff0cf5ff0e5fff0c4ffffff1ff0cf1ff0d4fffddf3ff8c5fff3e",
  "71ff4e4ffffff3ff5e49ffceffff9f51ff4f420ffcfecffcf24ffdf31ffdf71fffff4ffcf26ffff24ffefa",
  "8ffcffdffdf20ffdfffffff20ffcf2affef3dg14/dff0ffcf60f5c0e8f5c266f7f662f7ef40f5f04ff5c0f",
  "6f7f264f5c4f8fdc8f9f5d3fffffffff7e340f5c0fffffffef5e0dcfdcfd9fdd944f5c0g108/8ff8c8fff8",
  "c88fffdc8ff8cfcff8f89ff9f9affbfa8ff8dc8ff8c8ffffdbaffacbfffafb8fffefaffbeffff9e8fffccf",
  "9fffddaffdd8"]

/-- Packed bitset 24 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask24 : Nat := sunMask% [
  "g12/dg11/cffeg14/effefeafffeffffffbg12/effeffffffffbfffef9fffffdfffffcg137/cffefefffff",
  "ffffefeffffffcffefdg18/effffeg12/cfffefffffffcffefdg15/7g23/7fbg63/7g114/efffffeffff7g",
  "11/6g11/6fffffeg29/6g12/efffffeg10/effffffefaff7ef8ff6dfffffffeffeg11/eff6ffeeffffefff",
  "fffdf2g23/bfffef8ffeffffffff0ff6ffffffcffffffcfffadg34/eebffffdffffafdffffffeffeffffff",
  "ffbfffefffffff9ffbf9affefbfffffdfffbf1dffff5ffffff5ffff5fffffffffbff7ffff7fffffbg18/7f",
  "fff7g12/dg10/5fffff3ffffdfbffbfbbffbdfffffff7ffff7g11/3g15/bfb3ffff7g41/bg112/cfeffffc",
  "bffbdfffffffeffefcffffffbffffeeffeeebfffecfffbdfaffaffffffffag11/bg14/bffbfffffffffcdc",
  "ffbc80ff2defffffffffeffffffff3ff3f36ffeg11/3g26/bg11/bffbfdfff7fbg114/dfffdfffffdfffff",
  "ff5ff7f5g17/7g10/d77fffdfffffff7ffff7g18/dffff5dffffdffffffbffffb7g29/7ffff7bg10/3bg11",
  "/3ffff3g18/bg10/3ffffedbffbd5g17/5ffffff7ffef77ffff7affefbffffffeffeddffffff2ffafbg10/",
  "efaffeffbffbfdg16/cffffbf6g35/9ffffdffffbd5g11/2g10/eg10/bf1fffff1fffffffffbfbg41/bfff",
  "bfffffffbfffffffffbfbg34/cfffffffdff7g11/6f7g12/7fffeffffefeffffdffffedfffffff7ffff6g1",
  "2/dffeefffffffdff6ffffffffeg17/7g11/3fffffefffffag11/3g11/2g11/bg249/deg12/effefefffff",
  "fbfffffeffefeg10/dbg12/ag20/eg13/b"]

/-- Packed bitset 25 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask25 : Nat := sunMask% [
  "g12/dg11/dg17/efffffag35/bg11/dg268/bg324/7g47/9g89/eg23/dffffdg23/7ffffff7ffff7g12/7g",
  "29/7g28/7fffffbg12/bg11/7ffff7g11/bg65/bg120/bg16/dg18/bg11/bg52/dffffff4ffffeg23/36g4",
  "1/bg11/bg10/bg137/5g30/7g11/7ffff7g18/dffffdfffffdg47/7g12/bg11/bffff3g18/bg10/7g60/eg",
  "11/ag17/bfffffbg28/7g59/7g23/1fffff3g137/7g12/7g10/eg78/7g23/ag11/3g11/2g11/bg263/efff",
  "feg42/ag34/b"]

/-- Packed bitset 26 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask26 : Nat := sunMask% [
  "g24/dg59/bfffffbg11/dg262/bg178/eg215/dg11/dg35/efffffdg29/eg12/dg11/dg11/5ffffff5ffff",
  "5g47/7g12/dg10/5fffff3ffffdg24/7g11/3g23/7g41/bg137/dffffffbg16/dg58/cg11/deg24/7g53/b",
  "g10/bg124/dfffffff5ffff5g28/dfffffdfffffff7ffff7g23/ddffffdg42/7g29/3ffff3g18/bg10/7g6",
  "4/dfffffffbg17/bfffffbg28/6g35/dg23/7g10/eg12/1fffff9g112/cg24/7g12/7fffeffffffeffffdf",
  "ffffdg25/dfffefffffffdg41/bg35/bg287/bg21/dg13/bg35/"]

/-- Packed bitset 27 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask27 : Nat := sunMask% [
  "g24/dg34/bg24/bfffef9g11/dg262/bg178/eg83/eg131/dg11/dg41/dg25/bfffeg12/9g11/dg11/5fff",
  "fff5ffff5g17/7g42/dg10/5fffff7ffffdg11/dg12/7g11/bg17/bfffff7g234/bg27/ddg10/dg25/7g32",
  "3/7ffff7g11/3g36/bg10/7g42/7g47/bfffffbg28/6g40/dfffffdg23/eg12/1g143/7g12/7g15/dfffff",
  "dg25/dg11/dg358/eg28/dbg48/"]

/-- Packed bitset 28 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask28 : Nat := sunMask% [
  "g27/eg17/efeg11/bg305/bg201/6g11/6g35/6g47/7g11/eg14/6ffefffffeg32/bfffff8ffeffffffffc",
  "ff6g17/ag35/eg20/eg11/bg14/bf9g11/dffffffdffff5ffffff5ffff5g12/7g29/7g28/5fffffbg12/bg",
  "16/7g11/bg65/bg120/bg11/effffcg11/eeffefffffffefffffffffeg20/bg28/dffffff5ff7g20/7ff7f",
  "37g14/7g47/7fbg228/7g29/7ffff7bg10/bg12/bffff3g18/bg10/3g36/7ffef77ffff7affeg11/efffff",
  "fffaffafbg12/affeffbffbg25/6g59/2g23/1fffff3g120/dff7g11/6g14/7ffffffffefefffffffffeff",
  "ffffff7ffff6g12/dffeffffffffdff6g26/7g11/7fffffefffffeg23/2g11/bg263/effffeg29/bg12/ag",
  "34/b"]

/-- Packed bitset 29 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask29 : Nat := sunMask% [
  "g24/dg59/bfffff9g11/dg262/bffffeeg40/eg131/eg31/7fffff7g41/7g135/dg11/dcffffdfdffffcg1",
  "1/bfffffeg10/dbg28/eg11/d9g10/dg12/5ffffdf5g22/7g16/dg25/dfffffffffd5fffff7ffffddg10/d",
  "dg11/5g11/3g17/bfffff7g12/bg28/dg65/bg41/7g24/7g11/3g41/bfffff3g11/7g15/cg11/deg41/bg1",
  "8/bfffefffffefffffffbffffdg239/7g24/7ffff7g11/3g24/7g11/bfffff7ffff7g42/7g41/7fffffbff",
  "fffbg27/d4ffffdffffff7g11/2ffffeg11/dfffffdg23/eg11/d1ffffdfffffeeg40/eeg30/bfffffbfff",
  "ffbg21/dg12/7g11/7g12/7g15/dfffffdg19/7fffffdg11/dg155/7g47/dfffdfffffdf5fffdg113/eg17",
  "/dffffffdg28/dbg18/bfffffffffeg11/ddffffdd"]

/-- Packed bitset 30 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask30 : Nat := sunMask% [
  "g84/bfffffbg274/bg394/dg19/dffffeg28/dg42/dg23/5ffffffdg65/dg10/5g10/dg36/3g23/7g107/b",
  "g78/3g59/7g15/dg91/bffffdg264/7g53/bg101/bfffffbg28/6g40/dfffffdg36/1g156/7g15/dfffffd",
  "g25/dg399/dg49/"]

/-- Packed bitset 31 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask31 : Nat := sunMask% [
  "g84/bfffffbg11/dg262/bg210/7fffff7g177/dg19/dffffeg70/d9g10/dg12/5ffffffdg65/dffffffff",
  "fd5g10/ddg11/dg23/bg65/dg144/3g47/bg11/7g112/dg264/7g53/bfffff7g95/bfffffbg28/4g23/3ff",
  "ffeg17/dg35/d1ffffdfffffeg145/7g21/dg193/7g59/5fffdg209/dfffffdf"]

/-- Packed bitset 32 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask32 : Nat := sunMask% [
  "g24/dg59/bfffff9g11/dg262/bffffeg41/eg163/7g47/7g135/dg17/dfdffffeg11/bg46/eg11/d9g10/",
  "dg12/5ffffffdg39/dg25/dfffffffffd5g10/ddg10/ddg23/bg36/bg28/dg144/7g47/7g11/7g112/dg23",
  "9/7g66/7g17/7g89/7fffffbfffffbg27/d4g11/7g11/2ffffeg17/dg23/eg11/d1ffffdfffffeg73/bfff",
  "ffbfffffbg81/dg19/7g369/dg55/bg21/dfffffdf"]

/-- Packed bitset 33 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask33 : Nat := sunMask% [
  "g24/dg59/bfffff9g11/dg262/bffffeeg40/eg131/eg31/7fffff7g177/dg19/dffffeg28/dg29/eg11/d",
  "9g23/5ffffff5g22/7g42/dg10/5fffff7ffffddg10/ddg11/5g11/3g23/7g41/dg144/3g47/bg11/7g15/",
  "dg11/dg84/dg239/7g24/7ffff7g48/bfffff7ffff7g42/7g47/bfffffbg28/6g28/eg11/dfffffdg23/eg",
  "11/d1ffffdg126/7g11/7g12/7g15/dfffffdg25/dg11/dg358/dg28/dg41/ddffffdd"]

/-- Packed bitset 34 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask34 : Nat := sunMask% [
  "ddffcf99ffeafffffffdffcfdfffefffffffbffffabdffefb9fffaf9g15/bg16/ef9fffdffdffdfdfffdg1",
  "09/ddffceg13/dffdfffffeeg23/efdffdg29/efddg10/ddffddg10/eff7fffff1ffdg14/7fffbf5ffecfd",
  "g20/ebfffffffbfffffdffeff9ffdff1fffff5ffddg17/ef3ffff7ffffeffffff77g10/7g30/bffff7ffff",
  "fbfffff33fffbffffffdfffef99ffeffffffffbffff5g11/3fffff9ffffffbg34/7fffeff9g10/5g113/df",
  "ffdffdffeffffffffdffdfdfffecffffffbffffa9dfffdfbfffbffffdffdffdfffffebg13/dg14/dffffff",
  "ffdffdg19/5g17/d5ffff73fffbg17/bg13/dffffd9fffffdffddf7fffffdffccfbffe8fffffeg10/ecg11",
  "/bfffffcf9g20/ebfffffffbffffffffeg14/dfffdg108/dfffcfddffeffffffff7g16/37ffff9fffeff5f",
  "ffffdfffff5ffffffffeg11/ef7fffffddffdf33ffdfddffdg20/bg22/bg12/bfffbg41/ddg227/99fff9g",
  "30/dffffdfbfffbf9ffdbfdfffdfffffbg12/7dg14/dfdfffdddffffdfffff9g12/5ffffdg12/dffffd7ff",
  "ffbfffffbg24/7fffffbfffffbg33/eg18/affffeffffffbffffdfffffddg28/dfffffd9ffffdfffffeebb",
  "fffag34/eefffffefbg14/efffffffbg11/bbg16/dffffeg36/bfffff5ffffeffffdfffffdg19/7fffff9g",
  "11/dg340/8fffffeffffcffffffcffffffbffffabffffcfffffaffffdbg18/bg17/bfffddffffdd"]

/-- Packed bitset 35 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask35 : Nat := sunMask% [
  "g24/dg17/bdg11/9g34/9ffffffdffffdg234/7fffff3g17/7fffbffffeeg40/effbg11/7g116/eg19/7g1",
  "1/7g47/7fffeg13/7g117/dg17/dg13/bfffff9dfffdg10/dffdg38/dg11/dg19/5g17/dg47/dfffffffff",
  "ddfffffffdffddg23/dg11/bg61/dfffdg112/cg31/7fffffdfffeg37/7fffffdfffffffffdfdfffdg20/b",
  "g35/bfffbg41/dg277/bfffbg24/7g65/dg41/7fffffbfffffbg33/eg23/eg11/dfffffdg35/d9ffffdfff",
  "ffeeg40/eefffffffbg35/bg21/eg36/bg15/dfffffdg19/7fffff9g11/dg351/cffffffdg17/dg10/dg41",
  "/ddffffdd"]

/-- Packed bitset 36 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask36 : Nat := sunMask% [
  "g24/dg30/dg34/9ffffffdffffdg234/7fffff7g17/7fffbfffffeg31/bg11/bg11/7g136/7g11/7g47/7g",
  "155/dffffcg11/adffffdg37/dg46/dg17/dg47/dg396/bfffbg41/dg264/dffffdfffffff9fffbfffffdg",
  "18/7dg16/dg89/7fffffbfffffbg52/ag59/9g11/eg41/eg30/bg11/bbg100/7g376/dffffffbffffbffff",
  "fdg11/bg18/bg22/dfffffd"]

/-- Packed bitset 37 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask37 : Nat := sunMask% [
  "dfffff9ffffeg12/dg11/bffffbg48/bg11/dg240/dg21/bg37/bg17/9fffffdfffdg108/dfffff99g16/5",
  "g11/3fffff9g48/dg124/dg40/bdffffdg84/5g17/dg431/bg12/bg45/ddg227/99g47/9g46/dfffffdfff",
  "fdfffff9g35/dg42/bfffffbg76/dg35/9g11/ebbfffbg43/bg34/bg59/bg400/dg17/cg11/efffffdg53/",
  "dfffffd"]

/-- Packed bitset 38 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask38 : Nat := sunMask% [
  "ddffff9dfffefffffffdffffdg17/bfffffbffffffdg34/9ffffffdffffdg113/ddg17/dg35/dg34/dg11/",
  "ddfffdg19/bg21/bg29/bfffffffbg17/bg27/ef3fffffffffeg18/7g30/bg10/bfffffbbfffbffffffdff",
  "fffbbg11/bffff5g11/7fffff9ffffffbg166/dg18/dg21/bdffffffbg59/dg22/5g17/dfffff73g40/dff",
  "ffffdfffff7fffffdfffcfbfff8g17/dg11/bfffffffbg29/bg23/dg112/dfffffdg35/dg47/dg11/dg24/",
  "bg22/bg12/bg45/ddg227/9ffff9g30/dffffffbfffff9fffffffffdfffffbg36/dg10/9g12/5g17/dffff",
  "f7g41/bfffffbg76/dg35/9g11/ebbfffbg43/bg22/bg11/bg22/eg36/bg47/bg11/dg340/cg17/cg11/eg",
  "59/dffffff"]

/-- Packed bitset 39 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask39 : Nat := sunMask% [
  "fdfffafffffffdfdfffffffff9fcg15/dfcfffbffeaf9fdfbfffffffffeeg17/effffdfffffddffffdceg1",
  "09/dffceffffffcffffcffffffeffefeg12/effeeeeffeeffdfdg12/eg19/cffcffffffffddfdddfffffff",
  "ffeef6ff6feg18/eff7fbeff6efeff6eg16/6ebg12/efffefefffeffbffff6bf6eeffffffeffefea7f2f6f",
  "fffffe3f7f2ffffffe7f6ffffffffa7f2fffffff7g11/3g12/efffffaffeffbbfffbfffffffdffefffffef",
  "57f0ffffffff5ff0ffffffff7ff2fffff1ff57f1fffdf9ffffffeffffbeg17/efdfffeffdfdff55fcfffdf",
  "fef8fffcf9dffdfffffff7dg16/2fffcffdffcffdffdffdg22/afffefag11/0dffffffffdffdffecadfbdg",
  "25/bdfbddfffbebffffdffdffcg19/bg14/bd9fffffffdfff9dbf9ffd5f9f5ffffff55fdf5fffffffffbf7",
  "75fff553fbfbg17/bg18/dffdfffdfffdf5fff1fdffcd9bffc89ff8dcffffffd1f4f0fffffffffefb75f4f",
  "419f0fffdfddff3ffe3fff2e3g25/dffddf1f5c0g112/cf8ffcc81ff7dcffffff4ff4f8ffffff6ff7faaff",
  "eccffffcafff5fffffef9fff6ebg12/afffffcffcefbffddf8fffdaffffd9dfffd91g12/bfffdffffff77f",
  "ff377g11/bfff3g11/7g28/dd9bfffbg221/bbffbfb37f3f7g24/37f3f7b3f3fbfbfbfbf7fbfffff3f3g24",
  "/bbfbfff3fff3ffffcf9ff9d9g15/4ffffffff6ff6f76fffc52ffaf3fffffffffcc9fff6eg13/afffefaff",
  "effbff9ddfffddffffffbfffcccfffaf6fffffffffbg17/aeffff9f3fffddffff8c1g33/9d9fffcdffffff",
  "aebfafafffeg11/bfbg15/aeeeffeeefbfbfffbffebfffaeg19/effeeg10/eeafffffcffffff9ff3f5ffff",
  "ff5ff2fdg12/3ff3fffffadeffffdffffaddfff3f7g12/bfffff9ffeffffffff9ff6ffffffffedg17/1g10",
  "/67ffffa5ffffedfffffdfffff1g22/bg18/9g224/dcfff8ccfffffcfffffffff8fcg11/efff8ddfff8fef",
  "fffdffffafffffag23/defffffddfffddf"]

/-- Packed bitset 40 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask40 : Nat := sunMask% [
  "g27/eg17/eg13/bg28/eg139/cffffcffffffeffefeg12/effeeeeffeeg37/cg58/bfff7g59/7g114/eg10",
  "/7g11/6g17/7g42/eg35/dfffffff7g17/7fffffffffefffffdg25/bfffffag11/8g21/dg35/ebffffdg25",
  "/bg14/bf9g23/5g11/5g17/7fffffbg47/dfffff1g29/7g11/bg65/bg112/efffffffdfffddffffffcffff",
  "cg12/effeeeffffeefffffffffeg20/bg11/bfffff8g41/7ffff37g64/bg228/7g29/7ffff7bffffbfffff",
  "bg36/bg10/3g36/6ffeff6fffffaffefbfffffffffedg19/bfffefaffeffbffbfdg171/bg49/bg12/dff7g",
  "11/6g14/7ff7fffffefeffffdffffeg26/9ffeffffffff9ff6g38/6fffffefffffeg302/eg17/eg12/dg35",
  "/eg13/"]

/-- Packed bitset 41 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask41 : Nat := sunMask% [
  "g53/bg34/eg11/dfffffdg113/cg12/eg11/eg60/dg11/dfffddg10/eg30/bffffeg41/eg131/efffffeg7",
  "7/eg131/dfffffeg31/bg10/bffffdfffffdg35/dg12/ddg17/5g17/7ffff7fffffbg36/dg10/dfffff7ff",
  "ffddffffd9bg16/5g11/bffffffbg16/7g41/dg112/cfdg17/5g11/7fffffbfffeg43/dfffffbfffdfdfff",
  "dfffffddffffffbg29/7g16/3g41/dg228/bffffbfffff7g24/7ffff7g11/bg47/7ffffefffffddg29/77f",
  "ffe7bffffbg10/d9g22/efbfffffbfffdg53/effffffbffffdfffffdg35/d9ffffdg12/ag34/eefffffeg6",
  "6/bg29/3g10/effffdfffffdg25/9g11/dg339/deg17/eg11/eg16/dg41/dfffffdf"]

/-- Packed bitset 42 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask42 : Nat := sunMask% [
  "fdg25/eg15/dfffffbfffff9fdg11/eg23/dfffffdg117/dg15/efffffffffefeg21/efffdfdg32/dg11/d",
  "dfdfdg15/eg25/bfff7fffff6g17/7fbg25/bffff7ff6g13/efffeg13/eg60/bffeffbbfffbg30/5ff6fff",
  "fffff7ff6fffff7g11/dg32/dg11/5dfcg152/bdg17/dg47/dfffffbg21/dg13/5fffff3g47/dfffdf7fff",
  "ffdfffdfbfff8fffefefffffffffefdg11/bfff7fff9f0fffffffffbfffbfff2fbg31/dg118/dg35/bg47/",
  "dfffffbfffffdg10/dg49/bg45/ddg227/bffffbg30/7ffffffbfffffbg15/bg45/9f9g15/7ffffffff7ff",
  "6ff7fffff3ffag11/cfbfffeg20/bffeffbff9g121/efbfffag39/efffbg13/ag35/efffffffcg36/3ff3f",
  "ffffeg11/efdfff3g20/bffeffffffffdff6g335/9g17/eg17/bfffff8g17/ag23/dg11/dff"]

/-- Packed bitset 43 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask43 : Nat := sunMask% [
  "g27/eg15/dfdfffffffff9fdg30/effffdfffffddffffdg122/eg11/effeg14/efffefeffefffdg34/cffc",
  "g23/efffffeg25/bfff7fffff6g45/bfffffff6g123/7feg11/eg11/bfffff9fffff9fffdfbg41/dfff5fc",
  "ffffffffcfffcg35/dg11/dg43/cg12/dffeg42/bffffdg78/dg13/5fffff3fffbg43/dfffdf7fffdg15/e",
  "ffffffffdffef9g11/bf7f5g18/eg32/dfffdf5ffdg115/cfffcg13/eg17/afffcg43/cfffefbfffdfcfff",
  "dfffffffdfffddg24/77fffb77g56/dfdg227/bffbg32/7ffffffbfbfbfbfbfffffbg50/bff9dg25/6ff6f",
  "f6fffcf2ffag11/ccbg22/efaffeffbff9ddfffddg116/bfbg19/bg16/efeffffffbfbfffffffbg24/efff",
  "eg42/dg12/3ff7g12/dg31/bg11/dff7g335/8cg16/eg17/9fffff8ffffffdffffbg29/defffffdffffddf"]

/-- Packed bitset 44 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask44 : Nat := sunMask% [
  "55fffc99f8f8ffffffb1f2f81ffcf8ffffff73f2fa31f1ff11f0f819f0fc5ff8ff31f4f8g12/ddfff91ff0",
  "f899f8f95ff4fc45fffc9dfbf9f7fefe85f2ff4ff4f8ffffff27f2fa25f1ff05f0f82ff2fecffcf825f0g1",
  "4/cdfffd0ff0f88df8f9cdfcfdcdffffc9f8fcfff6fec1f2fceff6fefffffff7f3ffc1f1fff3fafec9f4ff",
  "cff8fff1f1fcffffffd9f9fdcdffffcff8fcffffffc5f4fc5dfffd99f8fffffffefbf2fa0ffcf8ffffff2b",
  "f3fb0ff1fff9f2f819f1fdfffffaabf2faffffff0bf4fccdfff90ff0f899f8fd4df4fc67fffe89faf8f7fe",
  "ff81f2f82ffff8g12/01f1ff41f0f909f0fcdff9f961f0f9ffffff09f8fdcdfffd2ff2faa9fff945f4fc55",
  "fffd99f8fdf7f6fff9f2f91ff4ffffffff33f2fb1ff1ff11f0f999f8fffff8f931f0f9ffffff19f0fdddff",
  "f91ff0ff99f9f955f4fdg108/cdfffc8ffffaf7fffea3fffag12/a3fffaffffff81fff88dfffcffffffa1f",
  "ffaffffffaffffcddfff9cffffc89g10/45fffde9f8f9fffefff1ffff5ff4fdffffffabfbfb03ffff11f0f",
  "959f0ffcff8f965f4fdffffff09f0fdfffffb0ff0fbfdfcfdf5f4fd45fffcf9fff8f7f6fe93f2f80ff4f9f",
  "fffffa3f2fa01f1ff19f0ffffffff6ffafafff0f8ffffff89f8fceffffb6ff4fc8dfafd55f4fef5fffffdf",
  "ffef7fffefffffafffffag11/ef1fffff3fffaf9fffefffffag13/9fffefdfffffffffaf9fffbf5fffeedf",
  "ffea9fff8fffffebdfff9affff8ffffffabffffa9fffffdfff8edfffcfffff8edfffdffffffbdfffceffff",
  "9affff8a9ffffedfffe55fffc9dfff8fffffe91fff8fffffcffffff73fffe11ffff11fff8f9fffc5ffff83",
  "1fff8fffffffdfffcddfff91ffff899fff9ddfffccdfffc8ff8fafffefe89faf88ffcf8g12/8ff9ffc9f9f",
  "999f9fdcff8f8abfafbffffff89f8fccdfff9fff9f889f8g122/89fcf8fffefefffffffffcf8ffffff2ffa",
  "fa4dfdfffbfaf809f8fc4ff8f829f8f8ffffff4ffcfccdfff9cff8f8dffcfd4ffcfc4ffffcfff9f9ffffff",
  "9ff3f84ff4ffffffffeff6fe5fffff2ff2ff0ff1fc4ffcfaaffaf8g12/cffff98ff8ff8ff8f9ffffffefff",
  "fc8ffff8fffffe8fffffaffffcffffffaffffa8fffff8ffff88ffffccffff8affffaffffff8ffffcdffffd",
  "affff8affffbcffffc4dfffc89fff8fff6ff89f6fc0ff4f8g12/2bf5ff09f0f819f3fc4ff9f829f2f8ffff",
  "ff09f0ffcffff92fffff89f8f9cdf4fd45fffcfffffff7f7ff81f2f80ffff8ffffff27f2fa05f1ff45f6fc",
  "8ff8fccff8f827f2faffffff09f0ffcdfff92ff0f8effcfd5df4fcg325/5fffcf9fcf8f7f7fef1fff8fff4",
  "f8fffffffbfffaf1f5fff1f4f8fbf4fcfffdfdf3f6fafffffff9f7fdfffffffff4f8f9fef9fff5fc"]

/-- Packed bitset 45 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask45 : Nat := sunMask% [
  "f5fffdg13/1f2fffffcf9fffffffbfafbf9f9fff7f6fff9f0fffffbfffff4fdg17/bfffdf9fff9f9fff4fd",
  "ffffffdg11/cff7ff4ff5ffffffff6ff7ff7fffff4ff5ff6ff7g11/5g14/efffffcffdffdffdfffffdffcg",
  "14/6ffd1ffffeff6fffffffff7f3fff3f3fff3faffc9f6g11/3fdffffffd9fbffffffffcffefdffffffc5f",
  "6fdffffffbbfbfffffffffbf3g14/ebfffbbff3fffff6g17/3fbffffff2bffffeffffbaffffbbbfbffeff6",
  "ff67g11/7feff91fbff2ffff9g18/cff0ff39f1g11/0f9ffffff0bfbffefffffaffefbb9fff9cdf4fd7fff",
  "ffbbfffff7fffff9faff3ffcffffffff7bfafffff9ff3ff9ffbdf8fffff8fffff8ffffffff39g10/bffcff",
  "b9fdfffdfcg110/cdg16/a3g17/3fffbg12/cg16/bffffffag10/bcffffdfbg15/df9g11/9fffffffffdff",
  "fffffbfffbf3fffff1fffff9g15/dfffffff9fffffffffbfffffbfdfffdfffffdf5fffdfbfffdf7f6fff3f",
  "ffffffcf9fffffffff6fbf3f1fff9f0g11/bfbfff0f9fffffff9fbfffffffbfffffffdfbfdf5g112/effff",
  "feg11/bfffffaffffbfffffffbffffbbg10/eg10/bg18/efffffbffffbbbffffefffff5ffffddffffdffff",
  "ffbbfffffffffdffffff73ffff33ffff9bfffffbfffffffff9fffffdg17/b9ffff9fffffddg227/bbfefff",
  "ffeg11/efbfffffffffafb7dfdfffbfaff9bf8fffff8f9fff8g26/dffdfdfffcfd4ffffffff9fdffffff9f",
  "f3ff6ff6ffffffffeff6ff7fffff2ffbff0ff1fffffcfbfffafdg12/effffbaffcff9ff9fdg114/6dfffd8",
  "9fffdffffff89ffff4ffdf9g13/bfdff6fffff3bfbfffffff9fffbg19/bafffff9ff9f9fdfdff6ffffdg12",
  "/cff6g17/6ff3ff3ff4ff6ff8ffffffffefdfff3fbffffff8ffbffeffffbeffef9ffffffdff6g327/5ffff",
  "fdfcfff7fffff5fffffffcg15/5f5fff5f4g11/dfffff6fffffffffdf7g11/dfffdfffffff5ff"]

/-- Packed bitset 46 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask46 : Nat := sunMask% [
  "g21/efffffeg11/afbf9f9fffffffffbfbg11/cg23/dfbfffffffffcg110/eg23/effeg23/eg26/ddg10/c",
  "ffeg20/bbg11/bf7g14/effffbbff7fffff6g19/bffffffabffffefffffaffffbbfffffeff6g15/7feffb3",
  "ffffeffff9g18/cff0g19/9ffffff8bffffefffffaffffbb9fff9g19/7fffffffbff7g11/7ffbfffff9ff7",
  "ff9fffffbg20/7dg13/dfffffdfffdfdg225/dg11/bfffffffffdg11/bfffffff3g21/dfffffffbg15/bfd",
  "fffdfffffdg19/3fffffffff9fffffffffefbf3g21/bfff2f9fffffff9fbg15/dfffdf5g112/efffffeg17",
  "/eg17/bg41/eg11/bfffffeg11/dffffdg17/dffffff77g33/dg29/dg228/bbg31/bfb7dfdfffbfbffbbfb",
  "fffff9fdfff9g26/dffdfdfffdfdeffffffff9ffffffffbff3ff6g11/eff6ff7fffff2ffbg11/cfbfffefd",
  "g12/efffffaffcff9ffbfdg114/effffff9fffdfffffffbffff7ffffbg13/bffff6ffffffbfbfffffffbff",
  "fbg20/efffffdff9f9g45/7ff3ff3g23/3g32/dff7g335/cg17/eg17/dfffffcg17/eg23/dg11/dff"]

/-- Packed bitset 47 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask47 : Nat := sunMask% [
  "fdg17/9fffffffeg11/efbfffdfffffefffbg13/cg29/dfffffcg110/dg17/ddfffffffeg23/eg26/ddg10",
  "/dffeg21/bg11/bf7g19/bfff7fffff7g17/7fbfffffffbg17/bfffffff6g17/eff91fbfffffffdg18/dff",
  "0g17/0f9ffffff1bg10/bffeffb9fff9ddfcfdfffffffbg11/9feff7ffeffffffff7ffefffffdfffffdg26",
  "/79g13/cfffffffffdfcg110/ddg16/bg22/bg36/bg36/bg41/bg29/9g17/dg11/dfffdfbfffdfffffff7f",
  "ffffffef9g11/bfff5fff9f0g17/0fdfffffff9fbg15/dfbfdf5g154/bg53/bbg10/dg17/bbg22/bg12/bg",
  "46/dg227/bbg41/bfffffbfffffffffdg41/ddffffffffdfdffffff9ff3ff7ff6g11/6ff7fffff3ffbffff",
  "f3fffffdfffffeg20/bffeffbff9fdg120/bbg10/bbg28/7ffffffbg13/bg20/bfffffbffbfbg11/dg33/7",
  "ff3ff3g19/dfff3g32/dff7g335/cg17/eg17/dfffffcg17/eg23/dg14/"]

/-- Packed bitset 48 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask48 : Nat := sunMask% [
  "dffffd9ffffdffffffb3ffff1ffff9g11/bbfffff73g21/9g12/dffff99g11/5ffffdfdffff9dfff9f7fff",
  "f9fffff5ffff9ffffff37fffbbffffff7g34/ddffff1fffffbdfff9fffffdddffffddfffffffffed5fffff",
  "ffffefffffff7g11/7fffffdg22/ddffffddffffdg11/d5fffdffffff9g12/bg16/3ffffbbg28/affffff9",
  "bfffffdfff93fffffb9ffff5dfffdfffffe9dfff9ffffff91fffffffffcg12/9fffff7g10/dg11/9ffffff",
  "9bffffddfffd3fffffb9fff95dfffddfffff99g11/9ffff1g11/3fffff9ffffff3fffffdg22/99ffffdfff",
  "ff9g125/ddfffffffffeffffffbg22/afffffffbfffffffffdg11/affffffbfffffddfff9fffffff9g11/d",
  "g39/bfffffffbfffff9g23/9fffffffffbfffffffdfffff7fffffdfffcfbfff8fffffff7fffffffff9ffff",
  "fff7fffbfffffffbg21/cfffffff9fffffffffbfffffffdfffdf5g113/dfffffdg47/dg47/dffffdffffdg",
  "12/bbfffffffffdg12/9fffffbbfffffbg15/dg17/99g10/ddg227/99fff9g17/9g19/bfffff9fffdfffff",
  "dfffff9ffffffdfffffddg15/ddffffddffffdfffff9g12/5g17/dfffff7g10/dg11/dg12/dfffff9fffff",
  "bg124/ebbfffbg43/bg34/bfffffbffffbffffffdffffdg12/dg17/3ffffbbfffff7g10/dfffffdfffffbg",
  "12/dffff93g10/ddffffdg432/"]

/-- Packed bitset 49 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask49 : Nat := sunMask% [
  "g41/bfffffffbg166/dfffffddfffffffffeddfffffffffeg60/dg11/ddfffdg19/bg21/bg29/afffffffb",
  "g17/9fffffffffdg18/91fffffffffcg18/7g29/bbg10/3fffffb9fff95dfffddfffffbbg11/9ffff5g11/",
  "7fffffbffffff3g28/bbg10/dg125/ddg16/bg22/bfffffffbg21/affffffbg30/dg47/bg29/bg17/dffff",
  "f7fffffdfffcfbfff8fffffff7fffffffff9g11/bfffffffbg21/efffffffbg17/dfffdf5g119/dg95/dg2",
  "2/bbfffffffffdg12/bg12/bg45/ddg227/bbfffbg37/bfffffbfffffffffdfffffbg35/ddg10/9g12/5g2",
  "3/7g41/bfffffbg124/ebbfffbg43/bg34/bg22/dg30/7fffffbg22/dg24/bg10/ddg437/"]

/-- Packed bitset 50 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask50 : Nat := sunMask% [
  "dfffff9g17/dg59/dfffffbg11/dg113/dfffffddg47/dg46/ddfffdg41/bg37/bfffffffffbfffffff9g1",
  "6/9ffff9ffffffddg39/dg18/bbffffdffffdbfffffb9fff95dfffddfffffbbg11/dffff5g11/3fffff9g3",
  "5/bbffffdg131/dg40/bg17/dg24/dffff9g19/dg87/bg13/7g357/dg12/bg12/bg33/9g11/ddg227/9fff",
  "f9g17/dg72/dfffffdffffdfffff9g12/5g34/dg24/dfffffbfffffbg124/ebbfffbg43/bg34/bg557/"]

/-- Packed bitset 51 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask51 : Nat := sunMask% [
  "3f1245ffffff118ff932327332fa63110ac11050513100cf110f5d181045ffffff5744451000491000f514",
  "4fc5df88e910085f120261g108/acca8dfffffffc9ff99d9fb9aeeaabaeaaafac9889efeaabaeafbb8c9ff",
  "d8cc8a98f88898c88898c8889ffffffcdf9a9cc889f8cfaafffffffbbfbff3ffff33b7ff33373f7337bf33",
  "37ff33373f3f77fff3bf3f73f7ff3737bf3bb73f33377f3377ff3bbfffbbf7bf377f7f7200f05889a8d008",
  "f01111131244801000f0f801001654465800f1999999f000005c3020188888904000fcc8fc9898989fffff",
  "f00ff21280a0d88bf9d008f05000821284813030a01ffffff6189013f1f1908f887115931232a2f0018094",
  "01c892f2f238988891f181f420a2f644fc7889f9df1bf91f44ff5300f89020f81021f81b19f93082f9b081",
  "f85200fc9030f81ffffff0f2f81266fa3f98f89f12f91000ff12043859fd98d02cf8f044131fffffff15b1",
  "1005101ffffff806f194c5565ffffff034301004301006905045ff1cdfdcd22eb3g115/6002f5ffffff408",
  "f51400361ec9ac9c04a614f92417182c1ffffff4812656f02456322634f0f41f00241440f41edcac9450a5",
  "1400f6324020f88f88f008f138888ab20f403002a03001003232223200f9b2f101f1000030300070040031",
  "83003444f4fcdfecf22f81740022365c6e588f88d008fc1f480af22e2a3049a811191912181830cff99fc9",
  "08522e2a31b9191f4ccc50082f1048ff9999b9900899f0382a174ff4ddfffcdfffffffcefed747ff5546ff",
  "5547f47fdefcfdcefdddc7f45f47f4557ff45557f55546f55746f4fddefcf746f55ffefed20030dffffff0",
  "08f49100029200409444e4d44545d2fa23bffffff19511d00f009030009f2222f000009040f29ffffff010",
  "85900126ff22327aabaaf32af27ff22a7f6f6f7ff2a6722b2276322f7222f3f2a32772ef3272f2237f2222",
  "7622a2ff62f27abbaafaa2a3766666fa042f5affaaf00ff8145f4efffffff004a810050836544d5004f99f",
  "8d0a50f6081036f910040810fc0c10f4f818bc8891048931442a121f20f99989dc5ff4501c12363ef23fff",
  "fff41900f218039018f1f0990050184014380f1018021ffffff059f0189888901fa11ffffff20024fa89c8",
  "d22af2b400029200109cdcecd0010f9210049444f5daabeaf0180f9ffffff88a889315119060f0dcdcccd0",
  "40919001229240b05999f9d408f0101092f223b230f0f11ff190f210901200f193a3b27222f331319f1200",
  "9110009010f0f01898f89000911000b2ffff315999bdd999fbd131335b99b9d131b15999f9d31f355159f1",
  "fffffff11131513131d373337115335f59ff5bbbfbf111b151113372302458bf8ad47df452322232300010",
  "38a01031009ab9889130f1b4f56450300014744470304018b8a89078f018b888903ff11030225a8ffaf88f",
  "f9f00ff0f00f26f20f20f24fa0ff0f00f23f22f00ff1fc8f8cf80f0ff03ff4f20f02fa0f00f0cff4f89f88",
  "fffff1f15f33f2ff20f88988da2efa300102120000f8f8a89401401218001000f19081005111111fffffff",
  "200012222238c8f8989c889000911000229765645cddccf44ff45cedcef645645f67f6744dff5655465ccf",
  "fdd6e7f6764544547544567766744544544ff4fcddccf447c554f5665"]

/-- Packed bitset 52 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask52 : Nat := sunMask% [
  "3f1245ffffff118ff132327332f263110a4110105131004f110f59181045ffffff5744451000411000f114",
  "0f419f88c910085f100261g108/ac8a8dfffffffc9ff99d9fb9aeaaabaeaaaf8c9889afaaabaeafbb8c9ff",
  "d8c88898f88898c88898c8889ffffff8df9898c889f8cfaafffffffbbfbff3ffff3337ff33373f3337bf33",
  "37ff33373f3f77fff3b73f73f7ff33373f33373f33373f3377ff3bbfbfb3f7bf37777f7200f0588988d008",
  "f01111131200001000f0f001001654445000f1999999f00000103000188888900000f8c8f89898989fffff",
  "f00ff21200a05889f9d008f01000821200811010a01ffffff2109011f1f1908f805111911232a2f0018010",
  "018012f2f238988891f181f000a2f644fc5889f9df19f91f44ff5300f81000f81001f81311f91000f99081",
  "f85000f81030f81ffffff0f0f81262fa3f98f89f10f91000ff12043059fd98d00cf0f004131fffffff15b1",
  "1005101ffffff004f194c5545ffffff034101004101004101045ff1cdfdcd226b3g115/6002f5ffffff408",
  "f51400361e89ac9400a414f1241710241ffffff4812454f02416322634f0f41f00241440f41c98ac9410a5",
  "1400f6120020788f88f008f138888ab20f003000a03001003232223000f1b0f10171000030300030000031",
  "01003444f47cdfccf00f81300022365c6c588f88d008f81f080af22a2a3009a8111919121818100ff99f89",
  "08522a2a3139191f4c4c50080f1048ff199999900899f0182a174ff45dfffcdffffffdcefed747ff5546ff",
  "5547f45fdefcddcefdd5c7f45f47f4557ff45557f55546f55546f4fddefcf546f55dfefed20030dffffff0",
  "08f09100029200009444e4d44545d2f223bffffff19111d00f009030009f2222f000009040f09ffffff010",
  "81900122ff22327aabaaf32af27ff2227f6f6f7ff2a272232272322f7222f3f2a323722f3272f2237f2222",
  "722222ff62f27abbaaf222a3766666f2042f5affaaf00ff8145f4efffffff004a810050816544d5004f99f",
  "850850f4081034f910040810f40810f4f8189c8891048911042a121f20f99989d45ff4501812123af23fff",
  "fff01900f218011018f1f0990050180010380f1018001ffffff059f0189888901f811ffffff20020d88988",
  "d22af2b000029200109cdcecd0010f9210009444f5daabaaf0100f9ffffff888889111119040f09cdcccd0",
  "00919001229200b05999f9d008f0101092f223b230f0f11ff190f210901000f193a3b27222f331319f1000",
  "9110009010f0f01898f89000911000b2ffff315999b9d999f9d111335b99b9d111b15999b9d31f315111f1",
  "fffffff111315131315333337111315f51ff5bbbbbf111b151113352302058bf88d47df452322232300010",
  "30a01031001ab9889130f194f54450300014744450300018b8889070f018b888903ff11030221a8ff8f88f",
  "f9f00ff0f00f02f20f00f00fa0ff0f00f23f22f00ff1f88f88f00f0ff03ff0f00f00f00f00f04ff0f89f88",
  "fffff1f11f33f2ff20f88988d22af2300102120000f8f8a89001001210001000f19081005111111fffffff",
  "000012222238c8f89898889000911000221645645cddccd44ff45ccdced645445f67f67445ff5655445ccd",
  "fdd6e7f6744544547544567766744544544ff4fcddccf445c554f5665"]

/-- Packed bitset 53 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask53 : Nat := sunMask% [
  "7ff3g20/3efbffff0bffdcdffffddg21/d75ffff403ff940bff1effffdf8fffffffffd657g110/eg23/eeg",
  "10/eeffffefffffefffffcefffdg13/dfffdg13/dfffdeeg16/bffbg14/3f73ffff7bffffffff7f73ffff7",
  "fff7ff3g11/bfffffbff3f77ffbfffffbffffffffbfffff7ffefffffdcfefdg12/ececffffffffccfffded",
  "ecfdefffffddfdffffffffdffffffcfdfdecfcffccfffdcdedffffffffddfffd3fffffbg11/3fffffbffff",
  "ffffbffffffff7ffbf7bfffff3ffbf7fffffff7fffffffbffffffff3ffff7bffbfffffffff7fbg113/3f7f",
  "fd9fdffffffff73f7g26/6g17/dbfdfe47f5fc69fffdfff5fffdfdfeeg117/effff7g12/7f7ffffd9fffff",
  "ffffcf9fffff9ffdffffff6dfff5g19/63fffffffffefdffdcddffdff9g10/cg24/2afffedfffff62fffd4",
  "ffffff3g10/19fffffffffc74fffcfffffdfefffef8fffc03ffeffeff9ffcg14/afeg15/ef8dffag10/dff",
  "ffffbfbfffffffff8f8eff8fffff9fdfffdffdff8f8fff7fffffdffffdg12/7e7g10/eg28/d7fffdf77ff7",
  "fffffffeg15/dfffffdfff3g16/32g15/cdffdffa2fffffffffdf3fffffffff71bfdfffffff622g15/dbbf",
  "df4f3fffff3f7g26/6eg10/76f7fffffffff3f7ffffffff7bffffe3f7fffbfffffff7fffafffffaffff67f",
  "feff6g29/effccffff6554f7e7dffffef7f7ffffffd77ffff555fd6fd4g14/dedcfff45ff5bffaffbfd8ff",
  "ffffffbffbffefefffffffffef9fffef8ffdag19/9bfdffabg14/aff8fdeffafdfffffffffbffffbg12/3f",
  "ffd31g10/bffdg31/db9fff7f1g15/df9fdf53bfdfffffffd9ffdffffffff3g17/9ffffffffdf7afffffff",
  "f7fffffff79ffdf40ff5f40ffffffff5fd9ffdffffffff2fffffffff9d9ffdg13/d9g15/75f7f7ff9g15/b",
  "7fffff777fff557fffdfff7bfbfffffffff9557f7g129/3g11/bfffffffff7f7fff7fffffffbfffffffff7",
  "fffff7f7g27/7f3ffffffffbfbbg14/bf9fffffbbfffd9ffd7ff9f5ffffff5ffdf5g14/3bf7ff7fff9ffff",
  "d9dfdffffffff9d1bfdg108/"]

/-- Packed bitset 54 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask54 : Nat := sunMask% [
  "fff3g23/bffff2bfffffffffdg29/7f3g16/bg10/777g183/dg40/bg17/3f7g17/7fffff7fff7g35/bg149",
  "/bg20/bffbfffffbffbf7g24/bfffffbffbfffffffff7fbg113/7f7g14/73g47/bfdfff7f7fffffffdffff",
  "fffdfdffeg122/7g12/7f7ffffddg32/7g36/cddg41/ag11/eefffddg17/b9g29/eg14/bffeg14/afeg15/",
  "ef8dffbg10/dffffffbfbg15/8fffff9fdfffdffdffefefff7g25/7g39/dffffdg39/3g16/b7g22/bg10/d",
  "g12/bffdg26/bffff7f3fffff7f7g26/6g11/77g29/7f7g26/e7ffeff6g29/effffffff7d54f7ffdg22/df",
  "7fdg18/dfdcffff7ff7bffaffbffbffffffffbffbg20/ef8ffdbg19/9bfdg18/bff9fdeffeg11/bffffbg1",
  "2/3fffff3g69/dfdfff7fbg49/df7fffffffff7ffffffffdffdf5fff5g26/6g333/bfbbg14/bfbfffffbbf",
  "fffffff7ffbf7fffffffffdf5g15/bf7ffffff9fffffdffdg122/"]

/-- Packed bitset 55 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask55 : Nat := sunMask% [
  "fff3g23/bffff0bfffdfffffddg23/dffff523fff50g11/9g10/757g110/eg23/eg23/efffffcg40/dg38/",
  "77ffff7g11/77ffff7ffffff7g22/7g24/7g155/bf7fffffffffbf7g43/7fbg113/3f7ffdbfdffffffff73",
  "f7g26/6g17/dbfdfff7f5fd6g14/dffeg117/effff7g12/7f7ffffd9fffffffffcf9g15/6dg23/73g15/dd",
  "dfffff9g111/effeff9g17/afeg17/9dffag17/bfbg11/8fffafffff9fdfffdffdffffffff7fffffdffffd",
  "g14/7g39/dffffdg35/dfffbg16/bag22/bbfffffffffdfbg13/dffffffffbg16/dbbg11/3f7g38/7ff7g2",
  "1/bffffe3f7g21/bfffff7ffeg35/cfffff7d55f7ffdg15/dffffffff7g20/dfdcfffd5ff5bffaffbfd8g1",
  "1/bffeg11/efdfffffdffdag19/dbfdffebg14/bffdfdfffag124/9ffdffffffff3g17/9ffffffffdf7ag1",
  "7/9ffdf52ffdf55g11/9ffdffffffff2fffffffff9d9ffdg13/d9g15/75f7ffffdg22/777fff57ffffffff",
  "fbfbfffffffff9557g224/bfbbg14/bfbfffffbbfffd9fff7ff9f5g11/7g14/3bf7ff7fffbfffffdffdg12",
  "2/"]

/-- Packed bitset 56 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask56 : Nat := sunMask% [
  "fff3g69/77ffff73bg10/bg123/eg23/eg23/efffffeg59/bffbg35/3ffff7ffffff3g11/bffffffffbff7",
  "g17/bg122/bg11/bg29/bfffffbffbf7g24/bffff7bg14/bg113/7f7g44/6g24/7ffffeffffffff7g126/e",
  "ffff7g14/7g15/eg17/eg24/77fffffffffeg61/73ffff7g17/3bg10/77g17/bffffbbffeg23/efeg21/ag",
  "17/bfbg11/afffafffffbg84/7g60/bg23/bg53/bg12/bf7g38/7g24/bfffffff7fffbfffffff7g18/effe",
  "g32/efffffff7g23/7g39/bffaffbffbg11/bffefeg21/ag20/bg20/affefffffbg124/bg11/3g17/bg10/",
  "7affffffff7fffffff7bffff77ff7f77ffffffff7ffbg11/afffffffffbfbg41/bg15/bg23/bfbg144/7g2",
  "1/7f7fff7g17/7fffff7f7g38/bfbbg35/bg13/7g24/bfffffbg11/bfbbg110/"]

/-- Packed bitset 57 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask57 : Nat := sunMask% [
  "fff7g39/dg29/47ffff46ffffeg130/eg23/eeg28/ceg40/eeg34/7g25/7g29/7g27/efffffdcfefdg12/e",
  "eecg15/dfdfdffffffddfdg15/efffdeffcffccfffddg71/7ffff7g24/7ffff7g129/7f7ffddfdg59/dfef",
  "7f7ffedfffffff5fffdfdffeg122/7g14/7fffffdg17/dg34/67g15/cddg16/cg36/77fffd5g28/d7ffffc",
  "g11/efeg14/dg17/efeg17/dg14/dg18/cfcfffcfffffdfdfffdg11/7fffffdffffdg12/7g46/df77ff7g3",
  "3/7g17/7g23/7fffffffffdf7g13/dg25/dg13/7f7g39/7g11/7g17/7f7g11/7g18/effeg38/755dfff7df",
  "fffefff7g13/5fffdg18/dedcg11/effffddg34/dffdg20/dffdg21/dfdeffeg124/dffdg35/df7fffffff",
  "ff7ffffffffdffdf47ff5f44ffffffff5ffdffdg393/df5g17/7ffffffdffffddffdg122/"]

/-- Packed bitset 58 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask58 : Nat := sunMask% [
  "ff727ffffffffddffff7327bfbfefff54efff9fffbf9d9g11/0dffffffff7555ff544fff110g10/9dfbfff",
  "ffff7577g109/efeabg17/bfefeefbefeefffd9ff9fffbffefefbbcdfffffdc8b9ffbb99cfccdddd999fff",
  "ffffcffdfddd99g14/bbfbff7fffffff7ffb3b7fff7f7fff7b7ffb3f73ffff7ffffbf3fffffffffbfbfbff",
  "f7ff3bf7ffbffffbbffffbfffbfffff7ff67ff3fcdfedd55ff5f77fb7b6dfcf947ffffc1fff9f5f5ffcfff",
  "1ff9f99ffffffff3ff19cffcdd45f01feffffbcffdb9ffffffc5ff393f7bffbfbfff57dffd773ffb3dddfb",
  "775ffdfffffffdddff3f5fff1df9fff55ff9377fff755dfd771dffbfbffb9f9dfddf9dffd71bff67efffcf",
  "dfdff7ffdff77fff7fffff5f4fff475ffff7dfdf6f6fffcfffdff74fdf775fdfffffff5f7fdfefffffffcf",
  "ffffffffc74ffff76fffffdf9fffdfdff77fbbfffffff77ffff15ffdffffffff6fbbfdg11/35ffbf74fddf",
  "56fbffffffbfffffdfbffbg115/677fffffffffd5ff7d673f7bedbff9c5fffdcfbff9f1bfdfffffff49ff7",
  "fffffdd737f7bff7ffdf33fffffbffbffffffddffd9c53f7b3777ff99f9ffdddfffbfbbffb9fdff557fff5",
  "5dfff3373ff337fff3ff1fff319ff3333ff7777ff5d75ffffffffdffffffbf9ffdf13ffefffffafffdfffd",
  "fddffbfbfafeffbeffffdff9fffbf9f9fffff9bffffdfffefffbf9f99ffffddff8fffafffffbfdfb9ffbf9",
  "fffffff77ffffdfffddg17/d577ffd577g22/77f5df7fffdd77fdff77f7fffffffdfffffffffddfffffdaf",
  "efbffffffffddfdfbfbefbbbbffbffffffcdfffdbfbfbfffffff99fd9ffdfddfbbdd9dffffff898c9fafbf",
  "fbffffffd99df9ffffffff777faffbbf7fff7g19/6fffff7fffffafff3fafff7ffffbff3f737fff66ff6f6",
  "a3fffffbffffebfffffbfef677fff7affbffaff5dfffdg12/5d5ffd5f5ffb7d5dff1bdffbfbf8fffff8f93",
  "b7fff5d5cfdffffffbffffbffffffdbd9fbfd5bf927fa3fbbd89ffffffff7f33b6befffffffff63ffff73d",
  "dbf23ef3f3bf1fff3fc1bf3d3f9efccffffffffafffbbafccbdfbfb9dg114/ef6b3ff99ffdf5df5f673b3f",
  "6f3ffbg13/31f9f63af3bfbfb7ffbafbb7719f9654ddd51191fffbfbbcf9fb9d999b9f50b3ffff33f9b9ff",
  "ddfdfff7f333fbb9ffdfffffffb9ffd33f3dff79f1ffffffffb3b3f37131f777fff13733fffbfffffbfbff",
  "fffff9f533f6762ffcbf8bd57dfdd7733bb7b04f9f7cefdc7fff9fb99bf570f9b5ff6dff308b97f75df474",
  "4fdcb8a9fffffbfcf8cb9dfffddff0ffdffffbff9ffbffdfffff7f7fff9f7fff5fffff1fffff3ffbff1ffb",
  "ff9fdfff1fdfff3fffff7f7fff1f53g10/dbfffffbff7f73fffffffbbbbbff7ffff37bb3f3b1dffdffffd5",
  "13ff9fd999f111f1b1ff99g14/75dddf7ff7fbfbfbb9fddbfdb99d9b73b3bf7767ffddedff5ff5ffffefff",
  "f5efff7fffffddffffddffffdffffffff7ff55e5ff7f7fffffffff5575g10/efffdffdfff577f"]

/-- Packed bitset 59 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask59 : Nat := sunMask% [
  "fff3g21/bg11/dfffbfddg12/3fffffffff75ffff767fff15g11/dffbffffffff57g262/77ffff7ffffff7",
  "g17/7g29/7g113/bg19/bfffffbg27/bfff7fffff7g35/7fbg118/dg11/7ffbg26/6ffbfdg12/5ffbff6ff",
  "ff56g14/dfbg118/6g17/6f7ffffdfffbffffffcg17/49g18/7ffff77g15/ddfffffdfffbg108/efffffag",
  "17/afeffbg14/dffffffffbffffffffefffbfdff9ffffffffcfffafffffbfdff9g12/7fffffdffffdg17/d",
  "g31/77ffff7fffdg29/dg27/eg32/ddg12/dffdg24/ddfffdfffffffff7g64/7fffffe7ffff6g12/eg11/7",
  "g38/dfdfff7d5dffffdffffffeg10/7g27/dfddfffd5ffdbffaffbbd8g11/bffebefffffffffefffffffdf",
  "ffabeg10/bfffffbdbf9ffeg15/affcfdfffbfdg121/9dffdffffffff7fff7ffffbg13/75fffe3effbfbff",
  "fffbeffff7fff9f76fff515fffffffffcfdff9f9dffdff4ffffff7ff9bdffdg13/bdffdg12/77f7ffffdg1",
  "0/b7fffbffffff77fff537g21/9f57fffffffffbfffdg11/bfbfffbg19/7fffbfffffff3g11/7fffffbg15",
  "/bfffffdfffffdg114/bbfbg14/3bg10/d9fffbffddffffffff5g18/77ffff7ffffbfffffdffdfffffffff",
  "7g112/"]

/-- Packed bitset 60 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask60 : Nat := sunMask% [
  "g25/bfeg13/bfdfdg11/8g11/dfffffffff9fbg13/bg120/eg23/effeg20/efffffcdg34/cffffdddg16/b",
  "bg33/bfff7fffffffffbg15/bffffff3bffffbffffbbffffbfffffffff7g129/7fffffffdg15/dfdffffff",
  "fffdf9fff5g17/7g13/dfffffdfff7g131/7g17/7g15/bfdg23/5fffffffffbfffffdfbg118/6g17/67fff",
  "fedfff9ffffffeffffbf5g10/5dg15/bfffffffbg16/ddfffdf5fffbg108/efffffeg17/effffbg23/bg12",
  "/bffff9g12/afffffbffff9g12/77ffffdffffdg17/dffffff77g23/7fffffffffdfffffff7g21/dg228/b",
  "ffag26/7ffffb7dfdfffbfffbfbfafffff8ff3g29/dbf9fbfffff92fffffbff9g11/3ff6g11/6fffff7ffd",
  "ff2g14/cfffffbf9g12/affffbaffcfffffbfdg114/effffff9fffdg12/7ffffbg18/6ffffffbfbg11/bf9",
  "g17/beffff9ddf9fdg12/bg22/dg12/7ff7g17/bff3ff3ffffffff9ffbg20/9ff7ff77ffffebfffdg12/7b",
  "fff9fffffff7g10/77ffff7ffffff7ffff7g11/ebg15/9fffffdfffffdg223/dfeg17/eg33/dfeg15/dg13",
  "/efffdg10/"]

/-- Packed bitset 61 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask61 : Nat := sunMask% [
  "g19/7f3fbg19/bfbg11/3g23/7g13/bfffffffff7g110/eg44/bffffffffeffffffffefffffbg29/bg14/b",
  "bfbg13/bg21/3fffffffffbf3fffffffffbfbfbffffffbbf7ffbffffbbffffbfffbfffff7ffeg22/beg23/",
  "effffffbfbfffffffffbfffbffffffeffbffeg17/eg11/bg12/7fffbg24/bfffffbffbg26/bffffbbg144/",
  "7fffbg13/bg15/bg13/3fffbg17/bfffffffbg118/eg12/7fffff7g16/effffff3g45/bg13/7g112/effff",
  "feg17/eg28/bg30/afffffbffffbg79/7g262/bg42/bfffbfbfbffffffffbbg16/bg29/bffbg11/bffeg11",
  "/eg11/afffffbffffffffefffffbg20/bffefffffbg116/effffffbg10/efffffeg18/bffffeffffffbfbg",
  "11/bfbg17/bfffffbg18/bbg35/7f3fff7g16/b7fbffffffffbffbg23/7g434/"]

/-- Packed bitset 62 in the quad geo2r04pos y certificate. -/
noncomputable def certificateQuadGeo2R04PosYMask62 : Nat := sunMask% [
  "fff3g27/77g24/3g15/77ffff333g10/bffbg120/eg23/eg29/eg43/bg15/bbfbg10/7g11/7g12/3ffff7f",
  "fffbf3g11/bffffffffbbf7ffffffffbffffffffbg135/7fffbfffffff7g25/bg31/bg15/bg112/eg17/7f",
  "fbg26/6ffbg13/37ffbf7fffff76ffffffffbg126/ef7g15/e77g10/7ffffefbffffbbg10/bg18/7ffff73",
  "g23/bffbbf7ffffffbg33/373fff77fffbff3fffffffff33bg10/77g15/bfbffffbbffefffffeg17/efeg2",
  "6/bg12/bfbffbffffffffafffafffffbffffbg43/77g34/7g40/bfeg15/bfbefbg20/bfffffffffbg11/bg",
  "17/bfbffbffffffffbffbffffffff7fffag29/eg11/ag17/bf7bffff7fffef6ag11/effffffffeg49/7g23",
  "/7fffff7g33/bffaffbffbg11/bffefefffffffffeg11/ag20/bfbg18/bffefffffbg123/bbfffffffffef",
  "3fffeg18/33fffe3affbfbg11/73ffbf77ffff33fffffbffbffbffbffffffffafffffffffbbbg34/3f7fff",
  "fbg15/bffffff77ffff377ffffbfffffbfffffffffbg14/eg40/eg29/eeg10/eeg10/eg22/7f7g21/3ffff",
  "f3g17/3fffff7fffffbg35/bbbg63/7fffff7ffffbffffbbg11/bfbbfbg108/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R04PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R04PosYMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R04PosYMask2
private noncomputable def m3 : Nat := certificateQuadGeo2R04PosYMask3
private noncomputable def m4 : Nat := certificateQuadGeo2R04PosYMask4
private noncomputable def m5 : Nat := certificateQuadGeo2R04PosYMask5
private noncomputable def m6 : Nat := certificateQuadGeo2R04PosYMask6
private noncomputable def m7 : Nat := certificateQuadGeo2R04PosYMask7
private noncomputable def m8 : Nat := certificateQuadGeo2R04PosYMask8
private noncomputable def m9 : Nat := certificateQuadGeo2R04PosYMask9
private noncomputable def m10 : Nat := certificateQuadGeo2R04PosYMask10
private noncomputable def m11 : Nat := certificateQuadGeo2R04PosYMask11
private noncomputable def m12 : Nat := certificateQuadGeo2R04PosYMask12
private noncomputable def m13 : Nat := certificateQuadGeo2R04PosYMask13
private noncomputable def m14 : Nat := certificateQuadGeo2R04PosYMask14
private noncomputable def m15 : Nat := certificateQuadGeo2R04PosYMask15
private noncomputable def m16 : Nat := certificateQuadGeo2R04PosYMask16
private noncomputable def m17 : Nat := certificateQuadGeo2R04PosYMask17
private noncomputable def m18 : Nat := certificateQuadGeo2R04PosYMask18
private noncomputable def m19 : Nat := certificateQuadGeo2R04PosYMask19
private noncomputable def m20 : Nat := certificateQuadGeo2R04PosYMask20
private noncomputable def m21 : Nat := certificateQuadGeo2R04PosYMask21
private noncomputable def m22 : Nat := certificateQuadGeo2R04PosYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo2R04PosYMask23
private noncomputable def m23 : Nat := certificateQuadGeo2R04PosYMask24
private noncomputable def m24 : Nat := certificateQuadGeo2R04PosYMask25
private noncomputable def m25 : Nat := certificateQuadGeo2R04PosYMask26
private noncomputable def m26 : Nat := certificateQuadGeo2R04PosYMask27
private noncomputable def m27 : Nat := certificateQuadGeo2R04PosYMask28
private noncomputable def m28 : Nat := certificateQuadGeo2R04PosYMask29
private noncomputable def m29 : Nat := certificateQuadGeo2R04PosYMask30
private noncomputable def m30 : Nat := certificateQuadGeo2R04PosYMask31
private noncomputable def m31 : Nat := certificateQuadGeo2R04PosYMask32
private noncomputable def m32 : Nat := certificateQuadGeo2R04PosYMask33
private noncomputable def m33 : Nat := certificateQuadGeo2R04PosYMask34
private noncomputable def m34 : Nat := certificateQuadGeo2R04PosYMask35
private noncomputable def m35 : Nat := certificateQuadGeo2R04PosYMask36
private noncomputable def m36 : Nat := certificateQuadGeo2R04PosYMask37
private noncomputable def m37 : Nat := certificateQuadGeo2R04PosYMask38
private noncomputable def m38 : Nat := certificateQuadGeo2R04PosYMask39
private noncomputable def m39 : Nat := certificateQuadGeo2R04PosYMask40
private noncomputable def m40 : Nat := certificateQuadGeo2R04PosYMask41
private noncomputable def m41 : Nat := certificateQuadGeo2R04PosYMask42
private noncomputable def m42 : Nat := certificateQuadGeo2R04PosYMask43
private noncomputable def m43 : Nat := certificateQuadGeo2R04PosYMask44
private noncomputable def m44 : Nat := certificateQuadGeo2R04PosYMask45
private noncomputable def m45 : Nat := certificateQuadGeo2R04PosYMask46
private noncomputable def m46 : Nat := certificateQuadGeo2R04PosYMask47
private noncomputable def m47 : Nat := (sunMask% ["g2592/"])
private noncomputable def m48 : Nat := (sunMask% ["g2592/"])
private noncomputable def m49 : Nat := certificateQuadGeo2R04PosYMask48
private noncomputable def m50 : Nat := certificateQuadGeo2R04PosYMask49
private noncomputable def m51 : Nat := certificateQuadGeo2R04PosYMask50
private noncomputable def m52 : Nat := (sunMask% ["g2592/"])
private noncomputable def m53 : Nat := (sunMask% ["g2592/"])
private noncomputable def m54 : Nat := (sunMask% ["g2592/"])
private noncomputable def m55 : Nat := (sunMask% ["g2592/"])
private noncomputable def m56 : Nat := certificateQuadGeo2R04PosYMask51
private noncomputable def m56c0 : Nat := certificateQuadGeo2R04PosYMask52
private noncomputable def m57 : Nat := certificateQuadGeo2R04PosYMask53
private noncomputable def m58 : Nat := certificateQuadGeo2R04PosYMask54
private noncomputable def m59 : Nat := certificateQuadGeo2R04PosYMask55
private noncomputable def m60 : Nat := certificateQuadGeo2R04PosYMask56
private noncomputable def m61 : Nat := certificateQuadGeo2R04PosYMask57
private noncomputable def m62 : Nat := certificateQuadGeo2R04PosYMask58
private noncomputable def m63 : Nat := certificateQuadGeo2R04PosYMask59
private noncomputable def m64 : Nat := certificateQuadGeo2R04PosYMask60
private noncomputable def m65 : Nat := certificateQuadGeo2R04PosYMask61
private noncomputable def m66 : Nat := certificateQuadGeo2R04PosYMask62
private noncomputable def m67 : Nat := (sunMask% ["g2592/"])
private noncomputable def m68 : Nat := (sunMask% ["g2592/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [16810, 62, 22383, 68778, 114165, 31762, 22308, 126890, 33567, 65818, 188724, 30887, 98115,
    16933, 173674, 188241, 22421, 7105, 40272, 86151, 40519, 97836, 42036, 76904, 180767, 17966,
    23165, 7974, 86074, 120788, 120755, 120775, 22952, 45236, 102184, 7654, 120800, 60332, 167799,
    7375, 29602, 146668, 24553, 106622, 184615, 237570, 117660, 141083, 220846, 124977, 189760,
    170152, 8388, 164021, 44825, 42405, 60266, 45199, 81484, 34084, 203135, 73036, 19575, 31331,
    25874, 7782, 167324, 84594, 513, 50918, 203941, 65944, 172815, 78809, 168942, 66159, 42355,
    248509, 1384, 188292, 78701, 44759, 60272, 51313, 175870, 34410, 60179, 125056, 127166, 7872,
    155681, 151685, 45203, 168425, 25247, 31848, 50886, 180207, 987, 168811, 60295, 73261, 121109,
    203479, 19646, 52414, 214462, 179436, 26443, 134495, 66317, 45335, 79761, 170308, 60927,
    19133, 113380, 174633, 155838, 127837, 9318, 178359, 86504, 184832, 194667, 85853, 78020,
    180262, 160387, 1957, 198770, 156748, 107204, 128902, 176704, 164446, 108955, 118329, 69446,
    150937, 222658, 138347, 227100, 196920, 45456, 86261, 121920, 32132, 42214, 45549, 42654,
    170413, 142157, 99546, 68391, 185370, 164744, 185297, 32292, 92421, 42525, 127644, 26233,
    31384, 201354, 211230, 53962, 214443, 183337, 152158, 196963, 125715, 160474, 69341, 90061,
    66589, 201915, 185189, 179563, 180997, 128860, 28601, 3615, 2568, 142256, 43863, 66622,
    195452, 46367, 121709, 77473, 90741, 136334, 197553, 103022, 87734, 145616, 87759, 31684,
    213207, 121192, 213088, 194066, 172923, 61036, 40646, 98296, 26087, 80921, 219206, 23470,
    167970, 129942, 9946, 77288, 175614, 129978, 61645, 149419, 47439, 113407, 52683, 97654, 3262,
    66948, 3363, 109389, 162363, 211207, 43726, 135920, 195181, 61845, 256240, 108117, 91016,
    9551, 173006, 64532, 39185, 32658, 167358, 121043, 195050, 108060, 93401, 53280, 53327,
    138279, 38861, 19555, 92510, 10755, 81293, 80068, 47236, 71351, 51745, 32209, 102250, 215953,
    19928, 9390, 232271, 80957, 46227, 66978, 35521, 32594, 11306, 11334, 145518, 226417, 71299,
    151247, 201785, 113232, 90775, 221421, 170691, 118822, 79505, 11671, 79472, 11769, 251778,
    126984, 2633, 122234, 24679, 179539, 10487, 61242, 73708, 115808, 74441, 188896, 12237,
    134945, 130376, 12264, 231312, 257673, 205819, 130411, 54691, 204151, 206361, 241975, 82716,
    20532, 12323, 103273, 217560, 193769, 188914, 255655, 157578, 242858, 229880, 251136, 224314,
    12642, 200335, 219450, 109872, 214908, 122477, 12739, 128047, 231087, 231069, 259786, 83000,
    155980, 165299, 204251, 252550, 242917, 222564, 24834, 118873, 118014, 27187, 257691, 36328,
    225824, 145847, 259802, 142806, 85900, 163824, 130833, 152520, 135131, 185750, 241879, 122606,
    91157, 241047, 83198, 130884, 145871, 13210, 202232, 36448, 165511, 248541, 148272, 150167,
    137657, 131011, 88786, 223910, 177353, 245644, 194358, 244874, 259819, 106904, 5013, 113980,
    110340, 180361, 243485, 108285, 21020, 155746, 27389, 159921, 168380, 259698, 236201, 193915,
    79337, 179340, 201434, 67370, 101314, 192904, 69920, 196060, 118103, 114042, 221162, 48375,
    158771, 159527, 147104, 175164, 183642, 5409, 207933, 247891, 43008, 236394, 174782, 143838,
    208950, 257543, 158847, 206609, 143978, 110961, 239424, 56440, 21411, 79381, 208976, 56505,
    67441, 116940, 30424, 256413, 123203, 32938, 123245, 248319, 111088, 254372, 194621, 241278,
    259827, 253892, 56541, 123397, 247669, 67487, 213766, 227032]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [212200, 239988, 216634, 62905, 234634, 243690, 256424, 163336, 257287, 253927, 259845, 112721,
    175237, 191406, 248889, 224945, 75764, 215821, 201087, 21562, 256436, 211867, 239056, 259871,
    108737, 232969, 30607, 198045, 63186, 57198, 15298, 183661, 234585, 126379, 228069, 243043,
    191529, 253250, 181842, 195285, 75870, 144607, 57348, 181862, 75881, 128378, 194998, 126488,
    228676, 144666, 212286, 41805, 232117, 167637, 233739, 175743, 256717, 257344, 33175, 172149,
    111708, 227018, 43340, 212114, 6773, 68954, 148792, 76099, 85363, 105131, 176111, 101529,
    253117, 67761, 196515, 203043, 239835, 37858, 101553, 259880, 30751, 182076, 252463, 238205,
    49963, 203815, 210645, 250713, 215694, 112040, 146275, 218208, 137613, 208574, 83943, 227929,
    215725, 238217, 259901, 242612, 249372, 237023, 149025, 254150, 147282, 187071, 145226,
    247238, 58547, 220209, 207195, 246952, 22063, 133888, 248103, 167036, 84105, 68602, 16695,
    39767, 163096, 16799, 224003, 59051]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [39, 50285, 23966, 16819, 22219, 24996, 77889, 44115, 97476, 167129, 76853, 44271, 107137,
    39825, 135875, 40755, 150453, 168886, 187316, 6974, 225590, 44355, 167150, 50487, 50518,
    43397, 39897, 24036, 193202, 149825, 31276, 44215, 135889, 44180, 59494, 59278, 17208, 70578,
    27956, 107653, 22611, 127112, 167200, 78308, 70929, 68987, 17292, 17131, 196870, 59684, 50309,
    147490, 63994, 25182, 63848, 229782, 65848, 29442, 50816, 22442, 72913, 179947, 86183, 64118,
    25420, 194025, 91616, 23223, 28449, 108805, 71054, 50555, 184646, 118699, 72474, 18160,
    155764, 59933, 95967, 44832, 179840, 70343, 25941, 78908, 207246, 78743, 60197, 118277, 18350,
    84435, 113355, 212315, 167257, 51114, 90711, 179126, 91740, 167264, 200856, 118756, 29593,
    84389, 29940, 2032, 232899, 230397, 113657, 121993, 54472, 157336, 92896, 88267, 51099,
    200869, 50998, 80822, 102456, 1394, 42199, 229708, 64366, 79917, 198072, 227338, 136602,
    155486, 178411, 2059, 71176, 70878, 125257, 18564, 138057, 198208, 119221, 201156, 175138,
    52621, 149380, 136129, 90988, 115628, 54010, 20350, 47627, 121676, 44050, 26348, 31505, 17575,
    78894, 22857, 71087, 168018, 163373, 19091, 53519, 225148, 65242, 81593, 92284, 183548, 99262,
    96441, 61537, 140381, 96516, 192407, 216897, 147949, 214598, 47595, 175311, 147423, 23109,
    167386, 85870, 81996, 19403, 197780, 225455, 61945, 64594, 122368, 109542, 62107, 27069,
    134929, 77501, 130399, 251099, 4373, 151352, 125923, 4475, 167423, 198606, 39405, 251165,
    67218, 4920, 128143, 222840, 194371, 116399, 180341, 246568, 189280, 5284, 56037, 114021,
    191035, 223722, 236829, 174120, 233497, 242110, 247382, 104274, 150670, 225475, 123651, 37515,
    75752, 104770, 128317, 209035, 193998, 213891, 205213, 85397, 249279, 246133, 87232, 101910,
    218573, 218997]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [16859, 67967, 22236, 167735, 95809, 59311, 86141, 383, 43424, 76894, 7029, 68407, 164199,
    91767, 40500, 59406, 18090, 112943, 212937, 39787, 127129, 200701, 167745, 798, 156440, 51217,
    61365, 182233, 80784, 102292, 187926, 69348, 18176, 1156, 136259, 73008, 108589, 125434,
    151975, 34631, 1624, 142123, 46163, 109123, 3804, 197989, 73998, 3411, 71595, 47209, 115668,
    164896, 91042, 195614, 229841, 228246, 160671, 252470, 232091, 79664, 242499, 161545, 173401,
    6526, 149801, 124369]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [44111, 39811, 6825, 67967, 22345, 50377, 6879, 383, 140, 28439, 17302, 179095, 40500, 136259,
    60254, 51217, 182233, 187926, 184296, 109123, 115737, 3411, 73459, 7029, 66005, 193594, 81649,
    17674, 108589, 189792, 18279, 798, 61365, 26526, 69280, 46161, 3804, 195614, 165108, 130635,
    39369, 259906, 232091, 79664, 6526, 132981, 198617]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [44111, 64929, 39811, 67967, 95809, 63930, 39787, 193037, 96220, 91767, 44575, 77906, 68407,
    200667, 179095, 51027, 59311, 40500, 163997, 221313, 44377, 1156, 798, 80784, 34726, 187926,
    73998, 127129, 59789, 200701, 1336, 108589, 248495, 156440, 60254, 51217, 31016, 170716,
    130759, 195861, 216795, 208169, 76003, 180144]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [44111, 64929, 22236, 167159, 63930, 95809, 84, 16866, 39787, 76894, 96220, 193037, 179095,
    91767, 221313, 38592, 68407, 77906, 59311, 127129, 1156, 125434, 80784, 34726, 102292, 197989,
    73998, 136259, 108589, 798, 156440, 1481, 142123, 40098, 31016, 164896, 130639, 259906,
    195861, 253451, 208169, 173401, 76003, 154255, 105180]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [44111, 39, 39811, 22345, 44115, 16819, 67967, 24996, 77889, 6825, 97476, 24036, 44271, 50377,
    50487, 135875, 50518, 225590, 167188, 140, 17208, 68987, 28439, 39897, 187316, 149825, 40500,
    44180, 44215, 59494, 17292, 196870, 22611, 50309, 70929, 70578, 63848, 194025, 59592, 91616,
    60252, 97516, 70620, 64118, 179095, 187752, 207246, 163997, 78743, 31505, 86183, 50555, 73106,
    84337, 229270, 84435, 65316, 102100, 134129, 84389, 60197, 108805, 72927, 33701, 17822, 91740,
    184667, 25645, 3815, 164685, 71054, 164134, 81649, 51217, 121815, 91946, 101051, 146827,
    225148, 241009, 134516, 69280, 46161, 184296, 136129, 127678, 248495, 71087, 89883, 84671,
    125257, 43652, 18564, 189955, 203454, 99262, 197447, 89869, 180490, 42669, 152143, 149380,
    182418, 147423, 115737, 90988, 35205, 44050, 26338, 66005, 170249, 52426, 134650, 91933,
    227338, 46423, 2032, 178411, 175920, 43551, 66350, 19152, 121335, 81593, 78710, 174268, 32251,
    119221, 192385, 96516, 192407, 93195, 10001, 216897, 40080, 185338, 47595, 100507, 23109,
    85870, 74369, 165108, 77501, 251099, 103250, 12573, 55132, 83022, 39405, 232091, 4920, 128129,
    194375, 91196, 251253, 257852, 32830, 210346, 42943, 180392, 247382, 123488, 123563, 204854,
    194139, 94278, 226740, 208169, 257599, 258146, 197268, 21714, 213891, 257618, 105105, 205213,
    249279, 198617, 246882, 172253, 133221, 87124, 254610, 16116, 101910, 232188, 149178, 22150,
    218573]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [17017, 76853, 43397, 167150, 167129, 63994, 7029, 167200, 135889, 59278, 17257, 245, 225601,
    72474, 17131, 193594, 81368, 17511, 210791, 17302, 18350, 59684, 203012, 95967, 45134, 70957,
    78908, 80822, 157507, 51114, 137830, 118699, 179840, 17678, 189789, 18279, 29595, 71123,
    164554, 190166, 40755, 118277, 167257, 50998, 108589, 189792, 206490, 1467, 182233, 42557,
    125219, 168018, 183678, 66789, 92284, 87763, 232899, 52621, 26638, 3804, 30123, 142038, 73459,
    236683, 253183, 4373, 39373, 198606, 79664, 5284, 249520, 56037, 104274, 249180, 213789, 6526,
    156192, 30756]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [16857, 33523, 189681, 167150, 146631, 108758, 7029, 167200, 17239, 100706, 70992, 17257, 38540,
    167129, 17131, 96220, 210791, 175257, 31251, 29560, 44464, 59278, 225601, 81368, 203012,
    41336, 167257, 184576, 45134, 84613, 59684, 137830, 17678, 96088, 108589, 189789, 189792,
    125219, 164554, 208805, 190166, 150002, 170567, 245, 129262, 51165, 18279, 1467, 182233,
    71123, 2983, 183678, 92284, 23093, 26638, 73459, 211301, 216338, 251207, 30471, 225968, 6526,
    15735, 85959]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [64929, 33523, 193039, 43397, 108758, 146631, 44464, 40857, 63930, 63875, 100706, 167129,
    127112, 73100, 17257, 60037, 39858, 175257, 51027, 29560, 31251, 193202, 203012, 33962,
    127129, 96220, 72818, 96088, 189792, 18279, 174477, 208805, 89854, 170567, 216338, 17239,
    51472, 84613, 120566, 193442, 182233, 125284, 81532, 52214, 190166, 26638, 86766, 32355,
    127970, 88488, 251207, 30471, 225968, 132461, 6526, 76003, 199782, 85959, 24953]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [50285, 64929, 167150, 76853, 17182, 44464, 63930, 39825, 6974, 167129, 135889, 167200, 43397,
    127112, 193202, 44832, 96220, 59278, 72474, 95967, 18350, 78908, 34726, 68407, 167257, 179840,
    212315, 198208, 170567, 88267, 127129, 17239, 41124, 200869, 51114, 59684, 118699, 51027,
    18279, 80822, 29940, 168018, 125284, 92284, 8639, 61537, 121676, 125923, 198606, 5284, 30471,
    104274, 132461, 76003, 199782, 88976]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [44111, 50285, 64929, 22252, 39811, 22345, 44115, 97476, 6825, 67967, 95805, 16912, 24036,
    17182, 17208, 63848, 22611, 68987, 167129, 44271, 193202, 63930, 77906, 44464, 135891, 70578,
    87396, 196870, 43397, 127129, 64012, 70620, 149825, 102076, 17239, 163997, 50309, 96220,
    125032, 51476, 50668, 25313, 31251, 50555, 25224, 113160, 51027, 155770, 200667, 100734,
    120607, 8154, 193442, 81649, 86247, 72474, 91616, 8171, 73100, 39897, 179095, 34248, 155786,
    68407, 42374, 160023, 59592, 118699, 102100, 33701, 86179, 44496, 78908, 120844, 41124, 25922,
    59478, 91740, 9091, 212315, 66350, 125284, 151211, 9853, 88267, 24499, 91644, 84633, 176640,
    89822, 91946, 34726, 9175, 43551, 194219, 81532, 197447, 152143, 61537, 119223, 216897, 85870,
    115741, 53947, 126962, 54178, 67063, 121676, 44050, 78382, 32355, 33692, 71087, 91429, 52426,
    29940, 102481, 163706, 2124, 19091, 164539, 121335, 173759, 92579, 101025, 140474, 82256,
    40080, 47595, 100507, 182418, 147409, 136129, 151199, 220805, 53168, 88211, 35653, 88009,
    170567, 2607, 188882, 198606, 247804, 91196, 251207, 47785, 232467, 259925, 210346, 30471,
    204854, 194139, 224883, 146075, 213789, 104392, 149655, 208169, 216229, 250842, 123961,
    186661, 104904, 76003, 209508, 249245, 205213, 85397, 28326, 253588, 63480, 199782, 233990,
    198617, 246882, 112001, 240844, 231771, 58708, 172662, 64904, 218997, 220315]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [39, 16819, 77889, 167188, 50487, 24996, 225590, 135875, 17292, 44180, 167150, 6974, 44377,
    229270, 39825, 28441, 127112, 44460, 44832, 17947, 76853, 108805, 1156, 18350, 44575, 179947,
    187316, 29410, 194025, 84435, 72927, 164134, 179840, 248495, 80784, 227338, 18498, 46161,
    26338, 193037, 44215, 59278, 78743, 31505, 71054, 50998, 51301, 84389, 2032, 78936, 198208,
    151883, 217349, 175138, 10001, 31016, 164991, 90978, 82610, 125923, 195861, 13669, 104274,
    150670, 94278, 249180, 213891, 257618, 154255, 77784, 172253, 218573, 31172]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [39, 16819, 77889, 63804, 40225, 100706, 50487, 135875, 24996, 17292, 167188, 225590, 50377,
    44180, 229270, 28439, 39858, 187752, 44460, 40935, 179947, 194025, 33962, 187316, 17257,
    207246, 146631, 78743, 108805, 60037, 164134, 72818, 18564, 174477, 176400, 46161, 216338,
    26338, 63875, 31505, 71054, 42079, 65184, 248495, 25645, 84389, 227338, 18498, 9746, 130187,
    174701, 78969, 164991, 127970, 257599, 213891, 257618, 254610, 218573]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [27920, 100706, 40225, 25133, 63804, 102085, 44434, 17257, 244, 33962, 24053, 78762, 44377,
    85828, 41041, 50585, 120520, 72818, 99322, 248495, 17947, 63875, 72655, 60037, 164134, 44633,
    124955, 22869, 50937, 174477, 28441, 146631, 44460, 78739, 65328, 72691, 84389, 80784, 227338,
    190032, 129526, 66389, 198208, 174701, 82484, 26338, 4115, 91362, 102063, 65316, 38632, 45221,
    44575, 229270, 9746, 52082, 193487, 46528, 52151, 189980, 203454, 219195, 99262, 183783,
    217349, 101011, 73375, 73543, 33792, 78969, 164977, 185393, 10630, 10650, 109178, 54567,
    85132, 188970, 229186, 37205, 111082, 123325, 128303, 156134, 139937, 63428, 68562, 141659,
    58700, 31172]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [39, 22334, 6842, 16819, 127112, 44180, 167188, 244, 44377, 24053, 6974, 167150, 17947, 28167,
    28441, 39825, 31207, 76853, 44460, 44434, 44575, 44633, 72818, 72635, 59278, 1156, 45221,
    119684, 179840, 29410, 80784, 4119, 63875, 78743, 42079, 84389, 190032, 138310, 52151, 155798,
    198208, 217349, 101011, 73375, 73543, 73389, 170727, 175138, 146570, 164977, 32619, 117897,
    13895, 32960, 123325, 249180, 105009, 166525, 63428, 196450, 154255, 155655, 105180, 241163,
    84237, 31172]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [39, 50285, 64929, 6842, 44115, 39787, 97476, 16819, 150453, 16912, 167129, 127112, 86141,
    59278, 44215, 78310, 43397, 28441, 77906, 39897, 17083, 44271, 193202, 193037, 43424, 22697,
    6974, 44180, 68987, 135889, 163997, 127129, 176245, 167188, 25182, 39825, 28449, 76853,
    167150, 84, 44377, 72635, 96220, 50668, 41068, 18160, 44575, 34024, 72844, 179095, 78743,
    200667, 156440, 29593, 1156, 31495, 72913, 25443, 25941, 193442, 17947, 86179, 42374, 50555,
    184646, 50691, 118699, 179840, 33701, 72474, 91616, 91767, 60173, 118277, 7690, 18141, 51404,
    84389, 31505, 31989, 18350, 1336, 18377, 22857, 44633, 91585, 167264, 200856, 113355, 212315,
    42755, 200210, 40324, 98153, 90711, 81649, 44832, 78894, 51301, 91732, 78908, 80822, 29940,
    51797, 130318, 92896, 61945, 88265, 211325, 82610, 18176, 60197, 151896, 229708, 79913,
    198072, 80784, 18498, 141877, 190032, 34631, 138310, 2032, 2059, 92239, 34726, 70878, 125284,
    81532, 155798, 198208, 217349, 61537, 73553, 194599, 47595, 151051, 114333, 85866, 127678,
    121993, 90978, 179993, 172990, 225455, 39148, 121676, 4119, 31595, 51099, 17575, 28616, 61364,
    25978, 200889, 64366, 134644, 66715, 99396, 9145, 113330, 164424, 163373, 45786, 183678,
    179501, 106034, 138057, 78936, 52151, 121335, 84847, 170475, 197447, 96441, 32249, 73389,
    140381, 170727, 10938, 19984, 175138, 232899, 52621, 9979, 82256, 214598, 33848, 121971,
    147409, 136129, 31016, 164991, 3383, 117897, 81996, 19403, 84743, 96352, 137646, 35092,
    195426, 122135, 88011, 142038, 155424, 148008, 170716, 151352, 125923, 198592, 247804, 242056,
    160671, 181271, 195861, 222840, 116395, 246568, 116450, 56037, 253451, 158765, 13958, 42915,
    215927, 196096, 56271, 197139, 143805, 237162, 29313, 135358, 32960, 67461, 146727, 216795,
    104274, 150670, 146075, 208169, 144342, 173401, 193984, 6484, 256487, 76003, 210571, 186765,
    259271, 257622, 154255, 205213, 199780, 105180, 33922, 246133, 259942, 21836, 248234, 218248,
    192028, 259965, 42166, 141181, 237553, 218573, 31172]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [44111, 22236, 22334, 16866, 68817, 95809, 22219, 40422, 50487, 22611, 24036, 184559, 135875,
    167159, 63930, 24996, 157213, 50309, 149825, 17292, 50518, 44355, 188777, 40755, 63848,
    108805, 65848, 97517, 70578, 221313, 38592, 200869, 71054, 216244, 798, 84435, 227338, 52187,
    102292, 40585, 157336, 26348, 95888, 51114, 136259, 125434, 73289, 168018, 182382, 73375,
    80929, 73400, 221365, 147949, 54472, 197989, 73998, 3411, 112881, 13895, 123651, 37515,
    112001]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [44111, 39811, 67967, 50487, 17182, 44355, 70620, 17292, 225590, 135875, 167159, 24036, 50518,
    196870, 63930, 22611, 40755, 200869, 63848, 108805, 50309, 84435, 149825, 70578, 84505, 71054,
    29410, 25577, 798, 227338, 115737, 26348, 63994, 59789, 200701, 51114, 65848, 73306, 151883,
    152143, 149380, 40080, 54472, 44050, 128143, 30471, 226875, 85397, 249279, 198617, 105152,
    112001, 220315]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [44111, 39811, 22334, 16866, 244, 17182, 44348, 50487, 22611, 95805, 70620, 167159, 63930,
    51476, 157213, 28167, 63848, 17657, 70578, 108805, 50309, 44434, 59789, 45049, 613, 29410,
    90688, 51599, 73543, 115737, 149825, 95888, 45221, 42079, 206273, 9091, 164477, 73375, 152143,
    54472, 32619, 3411, 226482, 149519, 112881, 139116, 13895, 30471, 65721, 166525, 85397,
    105152, 112001, 241163]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [22236, 22219, 24996, 95809, 22334, 16876, 68817, 50466, 17182, 70620, 184559, 42003, 40422,
    167159, 68967, 40755, 135875, 157213, 108805, 124854, 31207, 613, 238660, 95888, 188777,
    29410, 97517, 196983, 63994, 120844, 38592, 200869, 18254, 136259, 65892, 798, 151975, 182382,
    129594, 65242, 170368, 40585, 157336, 3411, 53115, 44434, 65848, 97548, 1354, 193561, 24171,
    98927, 84435, 125434, 79579, 206273, 26462, 29974, 137564, 138126, 73375, 80929, 73400, 54472,
    141988, 71595, 64594, 251925, 149519, 112881, 139116, 13895, 56230, 222981, 30471, 123651,
    104770, 37661, 254089, 139812, 172267, 105152, 174984, 219068]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [44111, 72366, 33939, 100706, 22345, 68778, 31251, 33962, 22296, 50332, 102063, 70620, 64012,
    70992, 108758, 59433, 193039, 70668, 168356, 146631, 64998, 40857, 33628, 196870, 44464,
    120520, 87396, 22421, 31277, 17239, 17257, 135875, 167680, 86151, 50377, 25084, 68816, 30889,
    108799, 34168, 102100, 72818, 172815, 31505, 7465, 65316, 91644, 120777, 100387, 59478, 44307,
    149218, 59592, 119669, 234027, 22869, 22553, 113160, 175799, 198205, 73100, 160023, 40935,
    43413, 229270, 151685, 86216, 112837, 51165, 167745, 167282, 170132, 60148, 44405, 78811,
    65328, 81354, 234076, 8388, 169398, 184672, 84341, 84822, 65184, 34514, 155786, 207246, 84598,
    18408, 237570, 129302, 34248, 203150, 134143, 66646, 78691, 28189, 81649, 25922, 91740, 60037,
    149928, 125070, 84464, 184613, 45025, 24525, 59574, 59979, 120755, 45236, 84613, 22912, 38632,
    23165, 44998, 24499, 28620, 51499, 60430, 91933, 32201, 77035, 51982, 31680, 120921, 160324,
    180466, 60835, 91946, 125463, 65224, 107204, 194481, 45355, 9717, 125529, 19133, 113376,
    120421, 9222, 198749, 97947, 137890, 101011, 241009, 92785, 35521, 85870, 53206, 164655,
    209311, 212815, 73261, 9014, 184916, 71123, 71151, 89822, 227338, 91962, 190058, 164424,
    66771, 189945, 200903, 19175, 197807, 227090, 142131, 19777, 169485, 184751, 101716, 200189,
    187421, 87721, 172816, 79966, 42652, 9853, 69280, 173070, 198828, 9923, 232271, 190296, 52214,
    93195, 117882, 185338, 169508, 115565, 147423, 115737, 86766, 31384, 211207, 20392, 147970,
    107829, 192632, 118822, 93401, 53280, 164665, 65281, 67063, 93039, 82075, 47176, 88009,
    118840, 170567, 10749, 20433, 216338, 81293, 109542, 84777, 19646, 198072, 170279, 101995,
    179869, 134257, 145633, 45456, 102250, 96425, 78710, 174477, 203454, 52542, 134516, 26087,
    73552, 81803, 46137, 138165, 164744, 101170, 96601, 179757, 187954, 154744, 189257, 184296,
    216897, 40080, 11928, 46225, 100507, 127644, 72536, 211230, 155228, 185393, 182453, 220805,
    53168, 10516, 194806, 53279, 122099, 11620, 106030, 28601, 69246, 35205, 29737, 32725, 65587,
    93055, 11787, 85132, 46367, 91362, 43551, 193487, 105892, 60466, 40646, 192385, 46772, 201156,
    149419, 11075, 61677, 46858, 102780, 216920, 184281, 88091, 178457, 81241, 200203, 194254,
    80051, 87892, 82321, 96642, 52270, 136904, 190264, 44050, 188900, 62182, 206361, 154804,
    103250, 79114, 259982, 82757, 152285, 74596, 74635, 225763, 138701, 140554, 54936, 28781,
    221276, 200257, 259992, 151298, 146472, 155948, 155964, 88488, 12682, 136430, 181150, 195772,
    130757, 194334, 160559, 135083, 109971, 171194, 114724, 165495, 62438, 160729, 83340, 255388,
    210258, 85919, 36583, 69869, 148361, 13397, 110297, 180321, 233344, 237718, 88889, 148414,
    251207, 110342, 27301, 176516, 64731, 260000, 231448, 131176, 242700, 221678, 216757, 238534,
    257517, 5198, 110528, 131270, 260017, 255045, 215237, 93695, 188592, 259925, 27389, 224158,
    116694, 103874, 236226, 48241, 207861, 42943, 175650, 99894, 209843, 219694, 14013, 48375,
    143976, 204685, 171578, 224699, 227148, 144069, 166017, 111082, 260044, 212602, 30471, 131774,
    255746, 257780, 30515, 30536, 128214, 48609, 180632, 99104, 252672, 56654, 216587, 156929,
    227324, 62788, 206640, 255105, 239988, 56735, 260061, 150692, 154892, 257287, 94399, 149655,
    94516, 175237, 15100, 215896, 148675, 247418, 15164, 248891, 224945, 255161, 119297, 259386,
    238825, 253260, 182769, 229578, 212779, 132687, 240700, 246769]
private theorem eq22c0 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [126452, 57414, 234277, 209068, 187603, 108005, 232117, 233737, 238078, 205124, 6631, 111708,
    255200, 139939, 27720, 98702, 76099, 184030, 133066, 241859, 28326, 97303, 205921, 236171,
    16045, 254610, 137523, 224240, 24953, 37949, 114126, 67794, 111946, 166776, 238877, 141659,
    105636, 124524, 208653, 58708, 76621, 223515, 76702, 140206, 95665, 65775, 167070, 70253,
    260078, 150339, 22146, 218938, 128589, 163096, 50205, 162209, 239176]
private theorem eq22c450 : m22c0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 2, -1) (1, 0, 1)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 2, -1) (1, 0, 1) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [39, 33523, 6825, 77889, 62, 22383, 67967, 24996, 24036, 188724, 31762, 39811, 6926, 42036,
    28439, 114165, 68987, 126890, 44180, 187316, 40500, 44301, 149825, 188273, 91493, 70578, 140,
    163997, 50487, 64028, 173674, 42405, 39858, 34225, 70606, 217308, 245, 198061, 642, 33701,
    127166, 225601, 159577, 184576, 203012, 223578, 96088, 189792, 29560, 68131, 8414, 17292,
    137830, 70929, 27989, 90896, 175257, 203941, 180207, 248495, 25645, 65944, 114283, 96220,
    168425, 155681, 18279, 120796, 164134, 73106, 189851, 8217, 214462, 69420, 188852, 78120,
    108807, 128626, 125032, 78419, 3703, 183678, 127837, 208805, 9946, 127970, 22611, 78743,
    184703, 86183, 7982, 22952, 45203, 137749, 87734, 182233, 79579, 121815, 84671, 158515,
    178411, 8774, 175920, 151840, 26487, 43652, 164432, 150937, 125284, 3010, 78936, 254820,
    229801, 138147, 211260, 190166, 112487, 46161, 185297, 81841, 10159, 96657, 152061, 182418,
    234660, 138262, 138279, 195452, 164685, 17966, 41336, 60179, 120844, 31341, 25884, 168811,
    102184, 71073, 170249, 87759, 180262, 8733, 71167, 9150, 34640, 155381, 176704, 225144,
    118329, 18566, 66350, 189955, 86416, 125675, 152143, 119223, 19930, 68391, 96516, 117824,
    185370, 102529, 117761, 113909, 93202, 25863, 86711, 73856, 112504, 85005, 99577, 109306,
    180960, 233243, 3363, 175317, 150000, 88118, 151199, 126984, 188890, 26338, 229838, 205813,
    243322, 232300, 206039, 82856, 55132, 154841, 223846, 128129, 189280, 226563, 251253, 257852,
    188080, 32830, 198394, 215837, 214695, 242469, 194621, 94163, 123563, 234237, 131831, 194143,
    225968, 94258, 216634, 216645, 191406, 6526, 220080, 239097, 213891, 68954, 258486, 196515,
    133221, 87124, 197387, 16799, 224003, 162888]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, 4, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [59088, 16810, 16819, 97477, 225590, 189638, 38540, 59494, 167188, 189681, 7025, 44271, 17678,
    24127, 187752, 84397, 17131, 64118, 45134, 81368, 179095, 17822, 189789, 77431, 88298, 77473,
    44115, 71054, 1122, 210791, 1598, 2983, 155820, 213088, 19152, 23424, 197447, 98296, 149380,
    211301, 245644, 217748, 113980, 204854, 219997, 21714, 257618, 148792, 205213]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, 8, -1) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [59088, 179085, 16817, 29133, 97477, 40755, 137418, 189638, 38540, 63930, 189681, 7025, 44459,
    170066, 80672, 17131, 81321, 24127, 44486, 102075, 78664, 730, 44874, 114395, 33749, 102121,
    69156, 1598, 107277, 184995, 155820, 98296, 61584, 134539, 100425, 121676, 211297, 10733,
    4055, 108091, 185559, 4320, 143479, 154050, 49382, 148792, 16709]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [59088, 179085, 16817, 27920, 39798, 29133, 63804, 6878, 137418, 97477, 189638, 39786, 81321,
    63930, 33597, 170066, 29142, 65062, 63875, 44486, 72691, 19893, 114395, 33749, 90876, 9746,
    197447, 98296, 61584, 182400, 20079, 121676, 142048, 108091, 4320, 56008, 76003, 16709]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, 8, -3) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [16810, 16819, 97476, 63804, 7105, 63930, 63875, 44271, 187752, 51472, 72691, 73036, 170156,
    44115, 50518, 194025, 108585, 97516, 77473, 193202, 86074, 179095, 102121, 71054, 44486,
    203135, 85853, 18498, 9746, 213088, 46528, 81532, 121920, 197447, 89869, 98296, 182400,
    192403, 149380, 174701, 127678, 121676, 32355, 12573, 36090, 128047, 83000, 83022, 245644,
    91196, 113980, 132461, 76003, 154961, 21714, 257618, 205213, 253117, 64904, 220315]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, 8, -1) (1, 0, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [59088, 39, 179085, 6825, 39798, 16817, 27920, 63804, 188724, 29133, 31762, 24036, 137418,
    67967, 59163, 97477, 6878, 184573, 39786, 22383, 189638, 70578, 81321, 188273, 29142, 78664,
    31893, 33597, 40500, 63930, 126890, 44486, 187316, 163999, 225601, 90876, 203962, 63912, 98,
    96088, 140, 91493, 17292, 217308, 59341, 164047, 86232, 41336, 7445, 807, 24089, 188241,
    22611, 65944, 65062, 189792, 114395, 78743, 184703, 61272, 31341, 184576, 45203, 170066,
    45167, 30972, 59659, 137830, 68131, 158515, 26487, 19893, 134539, 78969, 142048, 195453,
    26348, 108091, 66258, 17966, 51100, 60179, 1082, 86063, 33749, 164134, 7654, 33692, 137749,
    41091, 145616, 1495, 157243, 121815, 198547, 164361, 34640, 118329, 38965, 18566, 66350,
    26590, 174664, 206456, 30014, 152143, 61584, 68391, 190166, 26624, 183291, 165014, 53696,
    102529, 52697, 100425, 93202, 174560, 86711, 73856, 79008, 78120, 122145, 4038, 121676, 77447,
    117992, 4320, 174766, 257852, 253399, 219648, 231802, 36844, 216634, 150710, 6526, 68954,
    95231, 16709]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, 4, -3) (1, 0, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [22236, 24996, 189681, 149825, 44459, 25159, 34225, 77889, 172726, 62, 6926, 17532, 50816, 9938,
    63875, 7025, 34345, 180207, 189851, 8414, 101623, 28439, 17131, 102075, 168811, 7848, 42092,
    1598, 175920, 152061, 211297, 130145, 196515, 133221, 175549, 220326]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, 8, -5) (1, 0, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [24996, 189681, 149825, 44459, 25159, 77889, 59219, 172726, 17302, 102075, 78005, 63875, 67994,
    34345, 17532, 189788, 8414, 63777, 28439, 17131, 114283, 7848, 70943, 42092, 121163, 42575,
    1598, 91980, 9746, 185370, 238686, 152060, 12054, 130145, 108317, 184512, 133221, 175549,
    220326]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, 8, -7) (1, 0, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [62, 189681, 44459, 63875, 59219, 218949, 17302, 102075, 34345, 78011, 8332, 67994, 17532,
    60104, 189788, 39811, 28167, 41124, 168826, 7848, 70943, 147868, 9746, 52082, 238686, 152060,
    35717, 203377, 220326]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, 8, -7) (1, 0, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [62, 24996, 189681, 149825, 77889, 6926, 63875, 34345, 189851, 9946, 39811, 8414, 175920, 41124,
    114283, 214462, 9746, 185370, 152061, 165678, 56008, 175549]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, 8, -5) (1, 0, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [59088, 179085, 22252, 6825, 27920, 16844, 63804, 29133, 62, 39786, 44147, 39811, 6878, 188273,
    187316, 59163, 63777, 33597, 137418, 22505, 29209, 78284, 63875, 29142, 91493, 31893, 17184,
    22611, 140296, 201255, 225603, 141800, 97843, 22968, 22639, 90876, 44486, 140, 164047, 27989,
    179103, 65062, 51100, 120844, 112338, 218949, 96088, 175870, 147545, 40318, 91692, 96235,
    84810, 89689, 7445, 60104, 137749, 31473, 63930, 41336, 1082, 86063, 168826, 91711, 42079,
    158515, 1724, 32355, 4091, 78743, 184703, 65944, 19575, 7974, 170066, 7654, 214462, 8774,
    98202, 51556, 26487, 147868, 9746, 52082, 164539, 127837, 46596, 225628, 92589, 20018, 66440,
    226599, 78969, 10099, 152060, 165066, 47221, 195453, 35717, 82138, 41124, 95986, 44898, 45016,
    184576, 33692, 34345, 120801, 31551, 184846, 41091, 145616, 66673, 51932, 41211, 160008,
    157243, 73314, 121815, 10868, 128902, 100978, 125284, 167774, 32125, 65440, 117639, 86434,
    183236, 19893, 167952, 61584, 85724, 20079, 112487, 77315, 26624, 165014, 102529, 102808,
    41445, 26177, 159595, 185327, 11195, 150950, 102917, 32658, 54157, 19459, 108674, 157383,
    71673, 79509, 4038, 19555, 73727, 81096, 54567, 194261, 82628, 189564, 130494, 67138, 140562,
    82848, 4320, 75017, 174745, 187499, 174766, 188970, 199294, 219648, 158686, 203377, 56008,
    210386, 161076, 78473, 216529, 213740, 127249, 162539, 259207, 117032, 234711, 37676, 75901,
    124000, 33162, 72286, 76003, 238045, 139839, 27659, 193001, 31142, 58547, 202912, 221004,
    251733]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 4, -3) (1, 0, 1) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [16817, 39798, 97477, 22383, 67967, 70578, 163999, 78664, 76906, 38552, 40500, 24036, 24996,
    188241, 17292, 189638, 96220, 86232, 102085, 164134, 8332, 77906, 198061, 225276, 113027,
    9946, 77288, 26338, 50309, 45203, 60076, 8414, 114395, 93202, 200231, 128865, 78120, 57583]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, 8, -5) (1, 0, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [16811, 16817, 39798, 25038, 22383, 24006, 97477, 163999, 38552, 126890, 67967, 188241, 24036,
    189638, 86232, 28416, 29360, 164134, 17292, 16953, 225276, 189788, 200231, 26348, 67994,
    66258, 95975, 41002, 60076, 807, 114395, 78120, 122145, 24811, 116445, 237996, 156135, 220326]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, 8, -7) (1, 0, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [16811, 39798, 25038, 24006, 22383, 97477, 38552, 78777, 34410, 67967, 78651, 149825, 102085,
    44633, 24053, 28416, 96220, 7322, 34188, 149847, 17596, 189788, 113027, 125494, 9946, 101144,
    96376, 26348, 16953, 67994, 95975, 18310, 137830, 216109, 61005, 174701, 24811, 118358,
    260080, 88372, 109633, 240883, 116445, 107625, 209731, 237996, 259247, 156135, 172158]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 8, -7) (1, 0, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [16811, 28896, 44460, 16933, 173674, 163997, 34410, 149825, 72691, 23004, 29360, 44633, 50309,
    22489, 102085, 96220, 77906, 16953, 175847, 164134, 113027, 8332, 169555, 9946, 53327, 96376,
    31997, 65176, 178340, 51310, 84537, 125269, 138339, 61001, 32132, 174701, 82256, 32685, 10654,
    138277, 260080, 176978, 240883, 248131, 211356, 116445, 205741, 101796, 212641, 161428,
    209731, 237996, 181874, 259247, 76832]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 8, -5) (1, 0, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [6825, 27920, 77889, 22252, 63804, 62, 24996, 39811, 25133, 24036, 188724, 70578, 17182, 188273,
    163997, 135891, 244, 63930, 7105, 77906, 76906, 63875, 102085, 17184, 91493, 16933, 64028,
    65818, 149825, 217298, 17385, 72474, 91616, 113027, 826, 127166, 198061, 17869, 188292,
    179095, 100734, 170156, 50309, 51476, 65160, 44486, 65062, 189851, 51212, 248511, 8414,
    120788, 128626, 72691, 69149, 7974, 96220, 73106, 34410, 151818, 51633, 98202, 121840, 51556,
    19893, 32355, 127970, 60179, 31997, 18034, 164134, 214462, 73314, 128902, 175920, 169555,
    46528, 1724, 108097, 52151, 32132, 197447, 152143, 20018, 9946, 174701, 182325, 179549, 73708,
    26338, 17966, 65944, 31341, 25884, 102184, 42079, 87734, 184832, 60800, 121815, 121217, 26487,
    164432, 182240, 9746, 92172, 125284, 164539, 127837, 121920, 77288, 185370, 185297, 147904,
    82256, 78969, 109110, 52246, 80986, 35431, 112504, 32578, 85005, 180960, 195539, 150571,
    207439, 151199, 128860, 61242, 138279, 126984, 188882, 120844, 41124, 178359, 31551, 84671,
    157282, 61442, 176802, 66350, 99436, 138347, 31717, 138093, 160261, 19928, 61584, 68391,
    66440, 183291, 212408, 47484, 159595, 89935, 86711, 92740, 138218, 150950, 11274, 3373,
    180997, 32658, 176294, 107075, 53327, 10630, 216321, 121676, 194263, 4098, 108199, 11805,
    257673, 205819, 254708, 240369, 54713, 190385, 185495, 103308, 118861, 67138, 103496, 55023,
    4320, 251795, 165245, 71832, 55132, 128047, 244614, 192737, 249441, 137657, 91196, 210743,
    211356, 257852, 239314, 193368, 80209, 157943, 56008, 215837, 193872, 210346, 110726, 158054,
    110961, 37205, 216529, 30454, 77733, 94163, 117079, 194139, 80384, 202557, 104392, 163336,
    128303, 178935, 98544, 136492, 75789, 151672, 191529, 123961, 104904, 76003, 154961, 31142,
    57583, 242602, 253588, 253107, 87124, 239835, 89088, 197370, 247238, 67933, 220315, 16799,
    224003, 162888]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 4, -1) (1, 0, 1) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [39, 16819, 33523, 67967, 22383, 95805, 28439, 6926, 137396, 167129, 126890, 40500, 31762,
    42036, 44180, 44271, 102076, 33701, 140, 173674, 44301, 34225, 40225, 187316, 50487, 108807,
    180207, 193202, 45199, 987, 70929, 27989, 203012, 642, 18279, 162363, 22611, 180767, 184576,
    50555, 45203, 33771, 225601, 96088, 248495, 25645, 29940, 78120, 195452, 17292, 85828, 86074,
    42405, 22952, 203135, 125032, 79579, 180262, 8733, 34631, 34640, 121335, 98296, 140474,
    112487, 46161, 243795, 73630, 160426, 99577, 164977, 3615, 164685, 77473, 116026, 82903,
    12573, 83000, 154841, 143479, 154050, 199782, 196515, 133221, 161873]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, 8, -1) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [59088, 39, 179085, 29133, 67967, 33597, 44147, 22383, 31762, 40500, 42036, 6878, 78284, 187316,
    44180, 70929, 90876, 27989, 22968, 91692, 96235, 124904, 168425, 170066, 225601, 164047,
    96088, 18279, 114395, 39786, 140, 41336, 45203, 112338, 92589, 77315, 10159, 195452, 82138,
    22611, 78743, 33749, 40318, 42405, 34345, 18976, 84537, 158515, 8774, 147868, 32125, 46596,
    183783, 183236, 225628, 85724, 46161, 26624, 165014, 53696, 152061, 78120, 54567, 77989,
    102664, 189564, 82856, 174766, 188970, 198394, 216634, 205639, 216645, 105083, 68954, 95231,
    196515, 251733]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, 8, -3) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [16811, 179085, 95805, 16844, 44147, 33597, 39786, 29133, 72653, 137396, 6878, 140, 102076,
    50487, 28896, 44460, 29209, 40225, 22505, 85828, 65983, 187316, 31893, 45063, 72852, 72999,
    175870, 225603, 90896, 179185, 22968, 124904, 41041, 175847, 96235, 44633, 147545, 31473,
    3824, 173674, 41336, 51100, 184576, 33749, 40318, 158515, 147868, 92589, 11893, 99577, 128974,
    86586, 4091, 82138, 78743, 45016, 102340, 79579, 125269, 209314, 167774, 32125, 46596, 79591,
    73375, 189989, 183236, 225628, 46161, 175128, 26638, 47070, 174048, 173076, 32594, 164977,
    54483, 175317, 157383, 10654, 79509, 54567, 35717, 176978, 189564, 248131, 130494, 207551,
    205741, 75017, 188970, 219648, 78473, 127249, 101796, 151398, 119316, 193001, 233848, 161873,
    202912]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 8, -3) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [64929, 67967, 95805, 22383, 44147, 39786, 16844, 167129, 6878, 72655, 137396, 78284, 22505,
    42036, 22611, 22952, 40225, 84633, 44460, 85828, 134095, 65983, 187316, 43397, 34004, 180767,
    72852, 25224, 22968, 147557, 17947, 175870, 44395, 45221, 124955, 78762, 248495, 28510,
    173674, 44255, 102076, 86074, 40318, 164047, 203012, 44633, 31942, 125032, 145466, 147858,
    41041, 45199, 99322, 124896, 29940, 9091, 34631, 32125, 217351, 11893, 26233, 50555, 987,
    155681, 121130, 102340, 9071, 34726, 46596, 151211, 73375, 189989, 183236, 98296, 92589,
    23485, 46161, 113407, 32594, 164977, 234676, 88265, 54567, 185269, 195452, 71351, 116026,
    165178, 12760, 205741, 75017, 188970, 75107, 228912, 110607, 48286, 67370, 206609, 123111,
    127249, 101796, 216634, 161873, 58700]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 8, -1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [16811, 44103, 22252, 16844, 27920, 6825, 100706, 62, 39786, 63804, 29125, 102063, 44147, 6878,
    137396, 187316, 244, 102085, 68816, 44460, 25133, 16933, 16953, 22505, 77906, 65816, 50519,
    135891, 72655, 81336, 41041, 97625, 149825, 137418, 17184, 87396, 173674, 28524, 22639,
    201694, 44633, 119815, 22869, 22968, 17799, 129302, 34250, 91607, 90688, 17869, 238962, 65983,
    68306, 124955, 184613, 179228, 59665, 66646, 189799, 22939, 40318, 125056, 77938, 86055,
    25922, 151009, 230382, 251631, 31846, 164021, 102184, 175847, 8059, 145466, 78739, 23165,
    41175, 34410, 59789, 91839, 89689, 69184, 51472, 45221, 96220, 175870, 86074, 138002, 98202,
    2202, 147858, 108955, 125269, 167774, 174048, 54567, 2635, 62107, 41124, 73106, 51932, 119964,
    79893, 164375, 73314, 89822, 81740, 118717, 10868, 10890, 136603, 156783, 134472, 200723,
    107204, 180806, 128902, 51556, 19119, 52472, 179869, 175061, 127214, 32117, 127837, 102507,
    183783, 115502, 80934, 77970, 52600, 20018, 174701, 9979, 241516, 66440, 11274, 85870, 72536,
    3845, 54483, 10242, 52940, 207439, 30220, 9559, 90128, 77419, 216321, 47627, 142256, 10754,
    81116, 46367, 39296, 47236, 102664, 41091, 121130, 219174, 121815, 84671, 164361, 29955,
    212313, 172923, 150554, 227090, 195407, 52151, 241191, 66389, 79591, 174477, 40646, 180824,
    183236, 170413, 79977, 19928, 92589, 101025, 174521, 86612, 23470, 65467, 23485, 84883, 89894,
    77308, 109359, 170600, 184075, 217411, 32658, 108674, 67043, 34925, 128867, 10654, 4038,
    20433, 43863, 32355, 212815, 82138, 89872, 31537, 184846, 182226, 218363, 121181, 51720,
    29972, 99436, 52082, 138093, 84847, 81608, 126949, 152175, 85706, 32164, 46774, 86665, 175128,
    3373, 102917, 93338, 164864, 190140, 113671, 176294, 44050, 259347, 241550, 225698, 88350,
    187995, 181033, 207039, 157549, 228261, 190385, 176978, 259982, 248131, 155948, 147050,
    165245, 55083, 208877, 256188, 229508, 169577, 192737, 247804, 230724, 207763, 62453, 88754,
    260108, 85930, 13428, 190801, 231437, 62516, 160757, 55627, 232423, 64709, 160771, 259506,
    148414, 110342, 205741, 47785, 200383, 75017, 232149, 113991, 176538, 13871, 188970, 245124,
    221678, 258682, 193872, 42878, 103895, 253451, 79337, 257324, 215926, 175650, 210361, 157142,
    143978, 171578, 204704, 191145, 67443, 227148, 199425, 240605, 14367, 260115, 227356, 245997,
    101796, 80231, 162846, 255756, 123315, 30536, 67496, 128212, 222133, 48653, 128260, 234234,
    187548, 194153, 131869, 178810, 14648, 255124, 151406, 239044, 104394, 231514, 201461, 94566,
    132401, 128303, 233597, 168209, 235088, 119299, 260139, 189671, 206939, 241353, 215445,
    124000, 260150, 21623, 202699, 33162, 227080, 67673, 70130, 238857, 226067, 94989, 193001,
    31142, 211088, 6692, 100121, 226401, 235788, 124220, 199935, 237472, 97787, 233848, 231632,
    27843, 124524, 16631, 250762, 159738, 91328, 27864, 58912, 89578, 251733, 162200]
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, 2, -1) (1, 0, 1) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [64929, 22345, 95805, 50309, 85828, 163997, 25084, 29209, 167680, 40225, 7105, 28896, 126793,
    64012, 39811, 63930, 31251, 70620, 102076, 120520, 31461, 17257, 18310, 149928, 25224, 43816,
    233187, 59592, 78691, 23004, 17947, 30889, 91709, 84464, 72818, 51027, 114296, 91409, 101686,
    91616, 172780, 24053, 45063, 127166, 43413, 72691, 147557, 120844, 38632, 160023, 17385,
    203135, 31942, 18034, 179182, 32109, 19575, 73181, 9746, 1724, 11893, 127644, 52890, 52901,
    151195, 128860, 234676, 157383, 216338, 91362, 69257, 24499, 7974, 45039, 151137, 28746, 9091,
    190058, 157282, 130268, 2890, 209314, 164539, 60991, 168944, 46596, 189980, 175552, 51599,
    40079, 19982, 19984, 115565, 146570, 29870, 164977, 198753, 155228, 115778, 109178, 79509,
    69246, 71341, 194263, 4098, 44074, 17964, 25874, 91644, 42079, 87734, 81697, 162334, 102481,
    73163, 121840, 60899, 169555, 138347, 125284, 158991, 121920, 87763, 73375, 73543, 189989,
    174269, 152143, 26067, 220619, 9348, 230406, 147904, 82256, 78969, 86766, 86586, 194806,
    93039, 42118, 138277, 68201, 19555, 251795, 185595, 12682, 207551, 109872, 248720, 4522,
    177171, 4838, 110297, 139014, 251207, 99886, 110961, 167556, 56487, 127249, 166017, 30471,
    222217, 230001, 212641, 33013, 194139, 14678, 80384, 149655, 15118, 227792, 248891, 229578,
    75901, 76003, 156134, 70182, 139939, 214168, 197370, 238205, 146266, 58526, 150436, 223515,
    160292, 218936, 163096]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [68778, 135849, 167129, 43397, 22308, 31207, 33628, 168356, 146631, 70992, 28167, 196870, 50474,
    201255, 65160, 826, 22952, 113160, 31867, 33962, 180767, 112954, 72852, 162275, 8388, 8414,
    18016, 120788, 248509, 182325, 33597, 44998, 178340, 91740, 151818, 200903, 192437, 40857,
    76906, 84633, 18408, 59478, 155786, 60430, 51543, 117641, 32132, 198208, 179539, 26233, 86596,
    71351, 65944, 31997, 65316, 84598, 120853, 120755, 120777, 45199, 81649, 33692, 200673, 60800,
    119883, 34631, 1608, 19133, 134257, 151211, 96425, 197447, 192518, 77288, 164744, 113407,
    147801, 180960, 32594, 150571, 185393, 164852, 200230, 126984, 127196, 202172, 223654, 106904,
    13895, 236224, 229186, 37205, 32960, 239988, 123681, 98581, 72282, 175712, 235433, 67794,
    248103, 202972]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [179085, 68778, 50487, 188273, 29360, 135849, 50377, 33628, 91493, 63777, 168356, 135875, 86151,
    201255, 196870, 113160, 43397, 140320, 72999, 826, 146631, 51310, 91740, 8388, 229270, 184672,
    180767, 72852, 33962, 31895, 51100, 44998, 120777, 178340, 40857, 65944, 7654, 33692, 168826,
    44486, 59478, 200903, 32132, 179539, 33597, 60037, 31997, 120755, 17596, 84613, 81649, 96235,
    155786, 189216, 160008, 102340, 108926, 227338, 101995, 134257, 31725, 140447, 8899, 198749,
    96425, 219195, 197447, 134516, 192385, 201156, 192518, 164744, 157313, 214593, 147801, 173076,
    150571, 185393, 74111, 126984, 4091, 127192, 136430, 175791, 236224, 37205, 111082, 161428,
    202557, 15201, 72286, 67794, 202912, 76832]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat := [6797]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat := [6797]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [59088, 179085, 22345, 6842, 95805, 39811, 22489, 50377, 64012, 25084, 135875, 188273, 29360,
    28896, 29209, 167680, 33597, 40225, 30889, 63930, 17257, 120520, 63777, 218949, 33962, 31871,
    158444, 59574, 44486, 113160, 78691, 8332, 31895, 51310, 63875, 45063, 160023, 127395, 7445,
    78777, 70992, 40774, 168356, 40857, 7654, 96235, 167861, 43397, 51100, 38632, 84613, 168826,
    84810, 42079, 134129, 9746, 64998, 44998, 18310, 178340, 1724, 140447, 65440, 120421, 158991,
    40079, 225628, 192385, 25838, 220619, 19982, 192518, 52675, 78969, 32685, 53246, 157383,
    31089, 71673, 4091, 47661, 102992, 60037, 107674, 18034, 17596, 112338, 34345, 102340, 158515,
    52439, 216109, 73163, 125494, 164539, 168944, 8899, 46596, 219195, 26087, 117814, 85724,
    26624, 84938, 54125, 155228, 54157, 19459, 194806, 122099, 74111, 79509, 96376, 71337, 121676,
    29748, 216338, 194261, 91362, 69257, 240883, 197012, 251205, 199221, 137059, 62669, 167556,
    162539, 166017, 117032, 56620, 14678, 80384, 161428, 209731, 229578, 75901, 237996, 72286,
    209068, 259247, 76003, 238045, 27659, 255436, 172158, 58526, 202912, 140206, 221004, 187239,
    112254, 76832]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [68778, 50309, 7105, 22611, 135849, 22296, 201255, 50332, 91709, 33628, 17385, 91740, 32109,
    196870, 184703, 65944, 120777, 81649, 72691, 155786, 169555, 185393, 45016, 120755, 149928,
    33692, 18408, 59478, 227338, 138347, 117639, 32132, 152143, 134516, 112487, 164744, 82256,
    159612, 115778, 42118, 138277, 213019, 260080, 189564, 199294, 260044, 212641, 196395, 167018]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [68778, 24006, 30853, 39798, 67967, 22611, 28416, 22296, 149847, 7322, 91740, 25038, 140,
    127422, 33628, 196870, 51336, 184703, 120755, 149928, 7669, 66029, 78651, 169555, 70620,
    95975, 95996, 84505, 136264, 65177, 120801, 18408, 91892, 91962, 219166, 134516, 115688,
    112487, 185393, 42118, 47221, 40171, 24811, 118360, 213019, 260080, 189564, 116445, 107625,
    199294, 167578, 234711, 206640, 136501, 149134]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat := [6797]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat := [6797]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [6797]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 18 24 m54 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [6797]
private theorem eq55 : m43 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, 4, -1) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c56c0 : List Nat :=
  [22334, 68778, 64929, 70620, 65816, 127129, 163997, 42325, 31207, 33628, 43397, 28441, 244,
    44434, 17017, 187732, 17182, 184573, 135891, 34004, 78739, 51476, 189717, 164021, 167324,
    28616, 86074, 84594, 45221, 119684, 73143, 81649, 96210, 34248, 29198, 50634, 72458, 559,
    22869, 50937, 7612, 86179, 50612, 147490, 167799, 126850, 17385, 44633, 25224, 50668, 34064,
    29401, 137667, 50904, 184434, 118699, 84337, 72844, 90688, 66646, 65892, 187692, 18160,
    193442, 18325, 34024, 238962, 8154, 168413, 125011, 8314, 200701, 120853, 44575, 89728, 22952,
    1384, 147557, 66050, 193067, 155786, 115153, 91767, 25349, 81041, 179957, 84464, 98927, 80822,
    25884, 84633, 127152, 134099, 89725, 33771, 72474, 91618, 200673, 91409, 17947, 42079, 9091,
    66715, 128840, 61412, 1608, 9145, 68353, 190058, 34707, 32111, 174009, 113355, 213088, 173033,
    174653, 179501, 51745, 61015, 122314, 70776, 99262, 208799, 217349, 73375, 46067, 18646,
    145620, 1435, 87759, 28744, 147440, 80784, 198770, 167907, 192490, 119883, 98202, 179480,
    121840, 121870, 130175, 51543, 130268, 34726, 51556, 19091, 42591, 170308, 175920, 45756,
    212315, 138339, 193487, 170224, 32125, 197807, 23357, 45951, 121891, 28538, 125603, 52151,
    170348, 60481, 60500, 137574, 198208, 138126, 73543, 60339, 176640, 78825, 79893, 151137,
    162334, 78020, 150925, 26462, 140415, 187707, 180877, 29974, 125284, 2320, 170475, 128935,
    175552, 98959, 189989, 246326, 3102, 106712, 189241, 35394, 79828, 74254, 82356, 33848, 66530,
    196963, 179993, 42765, 195426, 130086, 229118, 164852, 190140, 82484, 26908, 60610, 185263,
    234676, 185056, 115778, 65581, 134831, 87478, 47184, 226482, 92510, 148008, 251778, 93055,
    11787, 127192, 9617, 29940, 119870, 197969, 164539, 198801, 26067, 61537, 19930, 118472,
    192385, 81203, 20079, 81803, 140474, 147888, 175614, 26622, 206868, 185297, 97633, 184281,
    120028, 136637, 89935, 142373, 138496, 53772, 146961, 138218, 136904, 195423, 213047, 11893,
    101230, 92405, 3262, 79029, 71531, 3373, 26233, 159033, 151195, 169532, 96853, 43712, 99653,
    90061, 54046, 39148, 10377, 32641, 101736, 42396, 224376, 217411, 164868, 121563, 35612,
    54195, 93381, 119057, 10650, 151952, 88265, 3615, 54242, 213058, 2607, 157501, 10732, 39292,
    93096, 100202, 4115, 77473, 141323, 87491, 77012, 31684, 114383, 19913, 92579, 61566, 129915,
    96487, 61582, 23485, 205567, 82241, 82256, 109118, 69567, 174048, 109359, 127644, 164977,
    130048, 117897, 52901, 52940, 168466, 19403, 172990, 52994, 61845, 11972, 20356, 121544,
    226421, 157465, 71299, 71325, 126962, 200230, 165066, 54159, 23538, 130118, 34925, 10611,
    53327, 10630, 155424, 129783, 88298, 67106, 142157, 80919, 101655, 80008, 179459, 198888,
    61091, 82222, 187846, 115565, 52865, 229289, 2633, 88431, 74650, 103372, 54898, 165178,
    142489, 155517, 260170, 236631, 220380, 119434, 202136, 260185, 260197, 62320, 250792, 251421,
    79161, 67167, 188376, 142570, 247779, 109834, 192723, 125911, 202172, 142577, 248708, 198592,
    128033, 231087, 194334, 247804, 228886, 207621, 242048, 4593, 165337, 88618, 233258, 142732,
    115057, 91096, 85305, 165362, 251170, 243768, 103543, 71937, 233272, 39447, 103560, 207677,
    163824, 190670, 199163, 12992, 250491, 126051, 241879, 231418, 235945, 254331, 246470, 215167,
    165509, 62438, 148263, 83340, 148305, 110230, 122724, 88762, 138938, 138952, 260216, 231437,
    30305, 23689, 91196, 237703, 86989, 237732, 185947]
private theorem eq56c0 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, 2, 1) (1, 0, 1)
  c56c0 = m56c0 := by decide +kernel
private noncomputable def c56c450 : List Nat :=
  [244076, 246568, 205741, 143232, 231256, 232149, 187481, 141511, 219636, 260225, 221663, 93548,
    209409, 185976, 55767, 247869, 225314, 217808, 214318, 158686, 181446, 239912, 195943, 193334,
    140756, 79546, 55873, 202414, 260247, 110546, 110607, 143415, 256860, 55947, 93693, 153072,
    36845, 78245, 13895, 159921, 42855, 13917, 236205, 251449, 178742, 207850, 114021, 69920,
    13978, 143679, 210361, 217151, 147104, 211497, 236394, 56257, 232494, 222981, 210371, 5461,
    174121, 122923, 135358, 163574, 97040, 199367, 210389, 250829, 37090, 115021, 99957, 153271,
    140804, 192932, 224730, 210430, 64802, 111059, 229433, 131730, 32960, 30471, 123301, 255756,
    259831, 161312, 5606, 237316, 211637, 255587, 108434, 27466, 123433, 147147, 178790, 119526,
    161347, 48579, 56620, 244573, 213766, 233950, 178810, 206640, 113109, 207276, 209473, 216634,
    234993, 104356, 94345, 260267, 228581, 220459, 37386, 67542, 94435, 260282, 233561, 249639,
    260295, 67593, 30551, 37439, 98075, 153603, 132288, 100357, 252180, 188500, 117234, 132341,
    15118, 94566, 150194, 128303, 117266, 232595, 227792, 75764, 229675, 151672, 115090, 6329,
    57107, 114910, 23770, 108741, 242574, 258420, 259061, 231987, 233638, 166385, 210525, 6394,
    123858, 193984, 94829, 144504, 186587, 216203, 200513, 15370, 238825, 195271, 253260, 189671,
    75851, 15407, 157020, 132754, 126452, 244749, 124000, 75941, 144623, 228676, 64836, 33162,
    72282, 256905, 127279, 6484, 260305, 49173, 57472, 219997, 163887, 128428, 226966, 105029,
    238857, 254087, 43891, 43791, 253944, 120312, 154979, 258446, 259271, 119176, 255200, 166525,
    149692, 57683, 95152, 85363, 213941, 29106, 172192, 149710, 199782, 246882, 218110, 161774,
    105180, 87147, 199812, 218141, 176158, 196606, 238133, 186932, 240827, 76274, 260329, 87179,
    141015, 77862, 224241, 238385, 85463, 235433, 166755, 97787, 191959, 256587, 95523, 16344,
    172481, 112149, 256314, 238217, 112162, 41879, 242612, 89304, 237023, 95602, 176191, 260338,
    260356, 252963, 149060, 39711, 234059, 200017, 133757, 220271, 126648, 209124, 38328, 250033,
    76708, 76723, 223995, 198504, 67912, 159563, 84219, 90850, 260373, 160292, 31172, 159420,
    247325, 22179, 235298, 259144]
private theorem eq56c450 : m56c0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, 2, 1) (1, 0, 1)
  c56c450 = m56 := by decide +kernel
private theorem eq56 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, 2, 1) (1, 0, 1) (c56c0
  ++ c56c450) = m56 := (fastChain eq56c0 eq56c450)
private noncomputable def c57 : List Nat :=
  [16810, 22285, 41968, 39787, 50285, 29133, 16876, 6842, 22308, 31196, 77906, 150453, 167159,
    167150, 39897, 25182, 28449, 212793, 68817, 188241, 28167, 44348, 6999, 212458, 17083, 173674,
    50466, 38526, 86141, 6932, 167178, 17120, 193202, 398, 22421, 59278, 98115, 84, 30887, 363,
    127112, 40272, 97836, 76904, 40519, 24093, 167785, 63974, 22697, 167129, 7782, 72913, 125030,
    170152, 8189, 18016, 45199, 97548, 167264, 216267, 78701, 87392, 64274, 7690, 134197, 237570,
    157213, 230382, 18176, 31495, 168811, 141083, 124977, 155681, 44759, 31331, 50886, 50748,
    179095, 203135, 22776, 193561, 25941, 44377, 17966, 184692, 120844, 120788, 45049, 45237,
    18377, 33682, 95912, 147513, 91732, 25361, 95888, 68839, 31507, 987, 1354, 60272, 200667, 613,
    50918, 78908, 9175, 180767, 65929, 50555, 114283, 78811, 1336, 125070, 81405, 29410, 24171,
    31966, 69211, 208783, 159010, 51599, 61917, 60179, 1156, 22923, 18237, 60266, 98153, 184646,
    25443, 60332, 245567, 168942, 219125, 125463, 156781, 66317, 108894, 164446, 45786, 121335,
    149255, 85866, 87931, 211226, 152158, 141988, 125715, 26848, 180999, 19541, 30972, 81484,
    60295, 45267, 188777, 33662, 120360, 1794, 151896, 201123, 206273, 45631, 1957, 99396, 190032,
    134495, 73181, 114455, 98191, 174633, 125132, 102250, 184750, 18630, 170368, 42668, 3383,
    61833, 195181, 137646, 165041, 35092, 108119, 61945, 82434, 53115, 106785, 118348, 47236,
    51099, 65944, 40324, 90711, 91848, 18007, 197553, 184832, 18973, 29925, 52414, 201320, 255998,
    113330, 19133, 113380, 45852, 150558, 149331, 219166, 8904, 203988, 32249, 73389, 140383,
    87781, 9356, 102524, 170727, 10938, 19984, 146535, 73413, 61645, 113407, 101157, 32292, 92776,
    92785, 66978, 32619, 3411, 81996, 109139, 84743, 32626, 157079, 120122, 187393, 201785, 82456,
    190276, 114433, 128860, 157382, 230861, 11612, 164665, 138277, 88011, 121676, 10780, 126986,
    195452, 83000, 204251, 225788, 246267, 36328, 225824, 122602, 248847, 149519, 260392, 212150,
    131094, 152882, 258284, 139116, 237132, 116531, 253451, 201434, 67350, 163539, 204547, 67397,
    208950, 143976, 233511, 94032, 131620, 110986, 75253, 231475, 67441, 227144, 127254, 37240,
    213748, 146727, 194637, 162571, 246649, 104592, 236585, 168618, 132395, 132446, 174868,
    224945, 27579, 155711, 244881, 229221, 57214, 227181, 210571, 119131, 154255, 105152, 33922,
    203043, 239835, 95360, 146322, 83943, 31658, 224284, 222009, 259901, 254150, 58708, 141181,
    237553, 146521, 16742, 246307]
private theorem eq57 : m56 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, 4, 3) (1, 0, 1) c57 =
  m57 := by decide +kernel
private noncomputable def c58 : List Nat :=
  [24996, 22383, 30850, 22219, 22252, 42003, 136252, 60, 101920, 33567, 7105, 8388, 184559, 78310,
    188724, 39825, 22645, 68987, 17115, 76853, 101623, 16933, 179840, 127450, 97517, 175870,
    63994, 95951, 28566, 51076, 180205, 60927, 30098, 41345, 78580, 79579, 77204, 24377, 164424,
    53496, 78041, 121920, 114333, 157336, 183337, 61967, 169101, 211325, 19575, 7762, 45203,
    222613, 150028, 79913, 198072, 121830, 192312, 45335, 69446, 3724, 137564, 154676, 106034,
    207400, 207206, 125328, 175138, 52621, 221373, 151051, 121971, 147409, 40585, 46301, 35078,
    72551, 203167, 160463, 122234, 46367, 212815, 71363, 90741, 4134, 165327, 251925, 197139,
    161013, 169761, 216948, 117022, 104716, 250713, 215694, 208635, 39690]
private theorem eq58 : m57 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, 8, 7) (1, 0, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [22383, 39811, 95805, 22252, 60, 16912, 42036, 7105, 33567, 24053, 97617, 22611, 8388, 50309,
    45611, 39825, 149825, 76853, 59592, 157032, 188304, 175870, 9087, 16933, 24499, 45203, 115174,
    513, 72818, 113868, 60927, 78041, 19555, 59789, 19575, 66272, 188292, 29516, 121920, 147409,
    53947, 201354, 113443, 169101, 17575, 146668, 78580, 222613, 73312, 45335, 69446, 137564,
    106034, 152143, 175138, 232271, 121971, 115737, 87913, 113467, 200210, 90775, 113671, 52373,
    46367, 102992, 195690, 260407, 118875, 177353, 27301, 193915, 196096, 197139, 108486, 57158,
    228661, 85397, 250713, 215694, 133654]
private theorem eq59 : m57 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, 8, 5) (1, 0, 1) c59 =
  m59 := by decide +kernel
private theorem sp59 : fastSparse 18 24 m59 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c60 : List Nat :=
  [30846, 22252, 28884, 197481, 6824, 95805, 22383, 24053, 167201, 6899, 141, 97617, 31251, 41070,
    145484, 146807, 145466, 59433, 63994, 45611, 176598, 170196, 175870, 72655, 44943, 72818,
    167282, 188304, 78041, 61065, 7105, 24499, 44947, 87615, 40585, 19555, 25894, 24323, 51072,
    87734, 73312, 150028, 210729, 3724, 129897, 46596, 86332, 19228, 121920, 175138, 20184,
    147409, 105990, 99671, 113443, 12078, 102992, 4134, 165327, 260407, 118875, 90278, 177353,
    190825, 108486, 57158, 193971, 196450, 184144, 85397, 39576, 237472, 254806, 133654, 205376]
private theorem eq60 : m57 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, 8, 5) (1, 0, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [70280, 22219, 30850, 136252, 28884, 24053, 95805, 33567, 6824, 39825, 184559, 7105, 60, 72655,
    24499, 44943, 16933, 40309, 145484, 127450, 76853, 168881, 158465, 176598, 145466, 97517,
    95951, 33635, 157032, 119815, 61065, 168051, 59350, 78580, 63902, 87615, 91607, 180747,
    180207, 175282, 24377, 108674, 142243, 169101, 28056, 45611, 66272, 41345, 7454, 51076,
    120907, 150028, 198072, 121830, 86332, 207206, 68854, 175138, 3269, 40585, 107337, 113443,
    35078, 119382, 200210, 185402, 52373, 165087, 10787, 122234, 90741, 4134, 165327, 221591,
    140636, 176028, 253096, 39576, 133654, 208635]
private theorem eq61 : m57 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, 8, 7) (1, 0, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [95805, 187301, 16844, 22252, 6899, 95830, 97617, 50309, 22308, 137396, 167129, 28510, 77906,
    63930, 44348, 149825, 348, 44307, 59433, 212458, 50474, 39901, 44395, 72655, 28167, 173949,
    7105, 102085, 86141, 76904, 24053, 84, 31251, 217298, 30889, 16933, 193202, 44460, 239,
    146650, 40519, 16976, 41041, 42374, 100746, 203135, 8414, 59592, 198061, 119815, 87617,
    141083, 170126, 18034, 105867, 8189, 17239, 17964, 120844, 24499, 45199, 39999, 7690, 124955,
    50585, 78701, 117612, 175870, 173674, 45611, 179095, 72818, 100734, 29410, 8171, 105883,
    78762, 41070, 230382, 24093, 184615, 51027, 155681, 189799, 188304, 156563, 44759, 102076,
    59789, 18016, 78809, 1336, 29602, 31286, 25941, 91732, 60233, 193055, 248509, 34410, 180767,
    98153, 72691, 124977, 113198, 167282, 145466, 9175, 63875, 60272, 60332, 200667, 147522,
    45786, 68407, 73106, 9087, 134293, 77226, 98191, 19575, 50555, 102184, 115174, 120800, 51932,
    64366, 34631, 73181, 222627, 169555, 164446, 43551, 99018, 108097, 81532, 86261, 42214, 51599,
    89975, 147409, 201915, 69371, 128860, 157382, 78382, 126984, 81293, 102992, 31495, 91644,
    120775, 81484, 125070, 87734, 91429, 86375, 71151, 195209, 190032, 129575, 175282, 128902,
    51720, 174585, 194066, 8569, 150558, 92203, 203988, 84872, 40079, 101011, 206467, 9318, 87781,
    19992, 84883, 84958, 35378, 120067, 102418, 150950, 97654, 182325, 179539, 32594, 115741,
    61833, 190313, 183345, 256240, 137646, 20392, 114433, 54188, 113671, 47176, 69246, 138277,
    11707, 19555, 165086, 32355, 47236, 11805, 176774, 73312, 160387, 77182, 100978, 172923,
    155798, 197447, 174269, 170413, 26087, 46752, 9348, 90932, 9923, 174701, 164744, 129978,
    73838, 47412, 78089, 175128, 113407, 35353, 190184, 212408, 183163, 69545, 69310, 120035,
    80986, 112504, 211185, 164783, 100493, 134768, 20184, 182418, 87913, 32619, 213281, 160474,
    105990, 99671, 135920, 125735, 248977, 35873, 113467, 53087, 108119, 61945, 237278, 127704,
    128867, 53280, 164665, 23571, 68201, 142256, 79472, 194263, 185269, 4098, 126992, 44074,
    71351, 82914, 219450, 12797, 204243, 225788, 118875, 90278, 242434, 122759, 88786, 55608,
    116399, 62556, 188941, 152882, 180361, 200383, 75017, 205747, 188411, 188970, 238534, 193172,
    256842, 80177, 255045, 212184, 143479, 253451, 143552, 158771, 175164, 196098, 204577, 204597,
    204618, 204630, 161071, 143976, 14270, 75253, 253096, 260419, 56487, 67441, 227148, 141167,
    236854, 213748, 30454, 100653, 226720, 230001, 171759, 94210, 194139, 212200, 131879, 252707,
    186406, 204881, 104375, 75544, 189617, 48880, 97108, 155585, 117206, 148638, 194565, 196311,
    149655, 123681, 244700, 31624, 155711, 243010, 244881, 63141, 57158, 198045, 249198, 259395,
    210503, 37614, 57214, 186545, 37684, 241345, 57348, 104904, 135577, 173431, 156134, 218544,
    31142, 43807, 205145, 15605, 236977, 221306, 232641, 90504, 191850, 231272, 105361, 111946,
    245832, 238205, 237472, 146266, 112001, 222011, 259901, 238236, 196728, 260441, 218924,
    260459, 247238, 27843, 244014, 246952, 58708, 211132, 240133, 238907, 237553, 89539, 158389,
    202972, 89615, 253710, 234773, 84288, 187280]
private theorem eq62 : m56 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, 4, 1) (1, 0, 1) c62 =
  m62 := by decide +kernel
private noncomputable def c63 : List Nat :=
  [16810, 39811, 22383, 30864, 97476, 29133, 6825, 50285, 62, 6842, 114165, 44464, 188241, 27956,
    127112, 17208, 124854, 31196, 42036, 17120, 126890, 16912, 59278, 25182, 64274, 44271, 167785,
    22611, 188724, 6974, 40272, 97836, 18176, 146668, 172798, 167150, 18237, 50886, 6999, 44377,
    120788, 33682, 613, 117660, 78908, 8388, 114283, 18377, 147513, 87615, 22776, 157213, 24171,
    125030, 99396, 60927, 68987, 1156, 68839, 45237, 168942, 180207, 113868, 45335, 174633,
    121335, 78041, 125715, 195181, 218655, 180997, 10487, 88011, 987, 18007, 140285, 50918,
    206273, 255998, 45642, 66317, 113330, 79761, 19133, 69446, 127837, 8904, 102250, 149255,
    73413, 194599, 85866, 201354, 53132, 32658, 53168, 190276, 221421, 106785, 195452, 260407,
    67208, 180321, 106904, 149519, 251207, 193915, 204547, 67397, 238691, 127254, 137167, 75368,
    227032, 249180, 199648, 238494, 107583, 15482, 250713, 215694, 133654, 83943, 187276]
private theorem eq63 : m62 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, 8, 3) (1, 0, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [44111, 16811, 22383, 39811, 100706, 27920, 22345, 62, 6825, 50285, 29125, 44464, 63804, 42036,
    87396, 25133, 102063, 126890, 44271, 25084, 168356, 196870, 120520, 64012, 18310, 146631,
    28189, 120788, 102100, 172780, 8388, 69184, 17257, 160023, 33692, 113160, 54567, 65929, 59838,
    50886, 179182, 99322, 59478, 134664, 66350, 1724, 189980, 88009, 65944, 31341, 31997, 1258,
    43413, 102327, 51949, 121786, 60800, 89822, 1522, 134495, 66317, 19133, 46528, 46596, 66389,
    81538, 79591, 32164, 80934, 33792, 180997, 102917, 93001, 61202, 61242, 99745, 10754, 106904,
    251207, 168380, 103895, 161168, 80231, 227032, 249180, 119299, 253535, 214168, 259882, 248103,
    218936, 163096, 187272]
private theorem eq64 : m62 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, 8, 1) (1, 0, 1) c64 =
  m64 := by decide +kernel
private theorem sp64 : fastSparse 18 24 m64 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c65 : List Nat :=
  [30846, 44103, 16811, 197481, 39786, 39811, 100706, 62, 22345, 63804, 27920, 6842, 87396, 29133,
    141, 25133, 6825, 63777, 6932, 6878, 129302, 107172, 69184, 210790, 157213, 17120, 6999,
    184692, 1156, 18237, 95912, 147858, 187316, 31196, 16953, 18310, 25894, 44947, 40318, 175847,
    65177, 33692, 91709, 8059, 71192, 127214, 1724, 147965, 18216, 65928, 45237, 164141, 43413,
    81405, 147513, 120360, 206273, 89822, 19133, 99436, 149331, 8904, 46596, 158991, 189980,
    194599, 54483, 32658, 73637, 74111, 54567, 130691, 232423, 259506, 149519, 212217, 14678,
    43226, 119299, 98581, 238494, 260148]
private theorem eq65 : m62 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, 8, 1) (1, 0, 1) c65 =
  m65 := by decide +kernel
private theorem sp65 : fastSparse 18 24 m65 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [30846, 16810, 197481, 22285, 22383, 141, 29133, 28884, 80672, 44200, 127112, 6842, 97836,
    87396, 31196, 70567, 398, 167785, 42036, 50886, 145480, 17208, 44941, 64274, 125030, 44377,
    613, 95912, 197544, 147513, 50285, 6999, 18176, 18237, 18377, 157213, 167150, 184692, 1156,
    120788, 33682, 25443, 18007, 210790, 87615, 194045, 117660, 8059, 8302, 129897, 31331, 68839,
    7782, 44947, 50727, 45237, 164141, 69062, 89689, 81405, 1522, 174633, 45852, 125132, 8904,
    19838, 78041, 102269, 89785, 195181, 170660, 17120, 65929, 25894, 987, 114283, 60295, 170196,
    120360, 51949, 206273, 89822, 255998, 19133, 3724, 149331, 46596, 102250, 149255, 42668,
    32164, 73413, 194599, 245078, 211207, 211226, 3411, 141988, 61777, 113443, 26848, 19417,
    35094, 190276, 221421, 53221, 106785, 24792, 164655, 74339, 9582, 130240, 260407, 242428,
    232423, 149519, 57179, 235481, 75836, 238494, 252843, 186716, 15482, 49217, 205161, 254806,
    205376, 38211, 250392]
private theorem eq66 : m62 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, 8, 3) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat := [6797]
private theorem eq67 : m56 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, 4, 1) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat := [6797]
private theorem eq68 : m56 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, 4, 3) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R04.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,8,7) (1,0,1) R04.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,8,5) (1,0,1) R04.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,8,5) (1,0,1) R04.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,8,7) (1,0,1) R04.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,4,3) (1,0,1) R04.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,8,3) (1,0,1) R04.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,8,1) (1,0,1) R04.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,8,1) (1,0,1) R04.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,8,3) (1,0,1) R04.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,4,1) (1,0,1) R04.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,8,3) (1,0,1) R04.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,8,1) (1,0,1) R04.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,8,1) (1,0,1) R04.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,8,3) (1,0,1) R04.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,4,1) (1,0,1) R04.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,8,7) (1,0,1) R04.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,8,5) (1,0,1) R04.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,8,5) (1,0,1) R04.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,8,7) (1,0,1) R04.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,4,3) (1,0,1) R04.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,2,1) (1,0,1) R04.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,8,-1) (1,0,1) R04.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,8,-3) (1,0,1) R04.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,8,-3) (1,0,1) R04.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,8,-1) (1,0,1) R04.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,4,-1) (1,0,1) R04.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,8,-5) (1,0,1) R04.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,8,-7) (1,0,1) R04.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,8,-7) (1,0,1) R04.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,8,-5) (1,0,1) R04.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,4,-3) (1,0,1) R04.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,8,-5) (1,0,1) R04.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,8,-7) (1,0,1) R04.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,8,-7) (1,0,1) R04.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,8,-5) (1,0,1) R04.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,4,-3) (1,0,1) R04.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,8,-1) (1,0,1) R04.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,8,-3) (1,0,1) R04.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,8,-3) (1,0,1) R04.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,8,-1) (1,0,1) R04.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,4,-1) (1,0,1) R04.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,2,-1) (1,0,1) R04.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,8,-1) (1,0,1) R04.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,8,-3) (1,0,1) R04.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,8,-3) (1,0,1) R04.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,8,-1) (1,0,1) R04.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,4,-1) (1,0,1) R04.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,8,-5) (1,0,1) R04.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,8,-7) (1,0,1) R04.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,8,-7) (1,0,1) R04.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,8,-5) (1,0,1) R04.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,4,-3) (1,0,1) R04.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,4,-3) (1,0,1) R04.union m43 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,4,-1) (1,0,1) R04.union m43 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq55
    sp55
private theorem done43 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,2,-1) (1,0,1) R04.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done58 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,8,7) (1,0,1) R04.union m57 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq58
    sp58
private theorem done59 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,8,5) (1,0,1) R04.union m57 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq59
    sp59
private theorem done60 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,8,5) (1,0,1) R04.union m57 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,8,7) (1,0,1) R04.union m57 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq61
    sp61
private theorem done57 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,4,3) (1,0,1) R04.union m56 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq57 done58 done59
    done60 done61
private theorem done63 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,8,3) (1,0,1) R04.union m62 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq63
    sp63
private theorem done64 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,8,1) (1,0,1) R04.union m62 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq64
    sp64
private theorem done65 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,8,1) (1,0,1) R04.union m62 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq65
    sp65
private theorem done66 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,8,3) (1,0,1) R04.union m62 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq66
    sp66
private theorem done62 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,4,1) (1,0,1) R04.union m56 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq62 done63 done64
    done65 done66
private theorem done67 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,4,1) (1,0,1) R04.union m56 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,4,3) (1,0,1) R04.union m56 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq68
    sp68
private theorem done56 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,2,1) (1,0,1) R04.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq56 done57 done62
    done67 done68
private theorem done0 : Certified 17 23 dirs17 dirs23 (2,1,4) (0,1,0) (1,0,1) R04.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 17 23 dirs17 dirs23 (2,1,4) (0,1,0) (1,0,1) R04.union 0 :=
  done0

end Sun273568.Quad.Geo2.R04.PosY
